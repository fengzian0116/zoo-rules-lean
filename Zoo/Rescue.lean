import Zoo.Semantics

/-! A conditional response game. Its edges are modelling assumptions.
    The visitor may use only the current observation, never the residual delay budget. -/
namespace Zoo.Rescue

inductive Phase where
  | search | counter | escort | quiet | excess | four | gate | outside
  deriving DecidableEq, Repr

open Phase

def sights : Phase → List Key
  | search => [.priorBreach, .lostParty, .lost, .seekingShop, .stripDuty]
  | counter => [.priorBreach, .lostParty, .lost, .atShop, .bluePresent, .blackPresent, .stripDuty]
  | escort => [.priorBreach, .lostParty, .lost, .blueResponds, .stripDuty]
  | quiet => [.rescueDen, .stripDuty]
  | excess => [.rescueDen, .allRoar, .extraLions, .blueEscort, .stripDuty]
  | four => [.rescueDen, .allRoar, .exactFour, .blueEscort, .stripDuty]
  | gate => [.reunitedAtGate, .lostBefore, .stripDuty]
  | outside => [.outsideZoo]

def policy : Phase → List Act
  | search => [.holdStrip, .reachNearestIn15]
  | counter => [.holdStrip, .tellBlue, .ignoreBlack]
  | escort => [.holdStrip, .followBlue, .goLions]
  | quiet => [.holdStrip, .hideBehindRock, .waitRoar, .waitFour]
  | excess => [.holdStrip, .hideBehindRock, .tellLionStaff, .waitFour]
  | four => [.holdStrip, .hideBehindRock, .checkBlue, .leaveLions]
  | gate => [.holdStrip, .distrustCompanion, .leaveZoo]
  | outside => []

def visitorRules := selects ["V"]
def legal (q : Phase) (p : Plan) : Bool := obey visitorRules .visitor (observe (sights q)) p

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

theorem legal_policy (q : Phase) : legal q (perform (policy q)) = true := by
  cases q <;> decide +kernel

/-- At the rabbit enclosure the strip is torn before the initial search state. -/
theorem strip_setup :
    obey visitorRules .visitor (observe [.inRabbit, .rabbitLaughter])
      (perform [.tearStrip, .holdStrip]) = true := by decide +kernel

theorem nonterminal_keeps_strip (q : Phase) (h : q ≠ outside) :
    .holdStrip ∈ policy q ∧ .surrenderStrip ∉ policy q := by
  cases q <;> first | contradiction | decide

theorem authority (r : Rule) (q : Phase) (p : Plan)
    (hr : r ∈ visitorRules) (ha : applies r .visitor (observe (sights q)) = true)
    (h : legal q p = true) : conforms r p = true := by
  have hh := List.all_eq_true.mp h r hr
  simpa [ha] using hh

/-- If both scenes give the same observation, one common plan cannot be legal. -/
theorem roar_alone_insufficient (p : Plan) :
    ¬ (legal four p = true ∧ legal excess p = true) := by
  rintro ⟨h, e⟩
  exact impossible v10_7 v11_2 .leaveLions (by decide) (by decide) p
    ⟨authority v10_7 four p (by decide +kernel) (by decide) h,
     authority v11_2 excess p (by decide +kernel) (by decide) e⟩

/-- The text singles out an excess. Under its literal reading, three roaring
    lions without a prior hold also allow the exit plan. No safety claim follows. -/
theorem three_lion_gap :
    let v := observe [.rescueDen, .allRoar, .blueEscort, .stripDuty]
    obey visitorRules .visitor v (perform (policy four)) = true ∧
      v .exactFour = false ∧ v .extraLions = false := by decide +kernel

/-- A separate gap after an excess: a fall straight to three leaves V10 and V11
    pulling in opposite directions until precedence is supplied. -/
theorem undershoot_after_excess :
    let v := observe [.rescueDen, .allRoar, .blueEscort, .countHold]
    applies v10_7 .visitor v = true ∧ applies v11_3 .visitor v = true ∧
    ∀ p, ¬ (conforms v10_7 p = true ∧ conforms v11_3 p = true) := by
  exact ⟨by decide, by decide, impossible v10_7 v11_3 .leaveLions (by decide) (by decide)⟩

/-- An adversary chooses which extra observations occur. One unit of credit
    permits one additional waiting round, anywhere in the two waiting states. -/
inductive Move : Phase → Nat → Phase → Nat → Prop where
  | found : Move search b counter b
  | answered : Move counter b escort b
  | led : Move escort b quiet b
  | roar : Move quiet b four b
  | more : Move quiet b excess b
  | restored : Move excess b four b
  | waitQuiet : Move quiet (b+1) quiet b
  | waitExcess : Move excess (b+1) excess b
  | reunited : Move four b gate b
  | exited : Move gate b outside b

def rank : Phase → Nat
  | search => 7 | counter => 6 | escort => 5 | quiet => 4
  | excess => 3 | four => 2 | gate => 1 | outside => 0

theorem decreasing (m : Move q b t c) : rank t + c < rank q + b := by
  cases m <;> simp [rank] <;> omega

theorem has_move (q : Phase) (b : Nat) (h : q ≠ outside) : ∃ t c, Move q b t c := by
  cases q
  · exact ⟨_, _, .found⟩
  · exact ⟨_, _, .answered⟩
  · exact ⟨_, _, .led⟩
  · exact ⟨_, _, .roar⟩
  · exact ⟨_, _, .restored⟩
  · exact ⟨_, _, .reunited⟩
  · exact ⟨_, _, .exited⟩
  · contradiction

/-- The exit must actually be reached. A dead end never counts as success. -/
def Wins (π : Phase → List Act) : Nat → Phase → Nat → Prop
  | 0, q, _ => q = outside
  | n+1, q, b => q = outside ∨
      (legal q (perform (π q)) = true ∧
       (∃ t c, Move q b t c) ∧ ∀ t c, Move q b t c → Wins π n t c)

theorem bounded (n : Nat) (q : Phase) (b : Nat) (h : rank q + b ≤ n) :
    Wins policy n q b := by
  induction n generalizing q b with
  | zero => cases q <;> simp [rank, Wins] at *
  | succ n ih =>
    by_cases hx : q = outside
    · exact Or.inl hx
    exact Or.inr ⟨legal_policy q, has_move q b hx,
      fun t c m => ih t c (by have := decreasing m; omega)⟩

theorem escape (b : Nat) : Wins policy (7 + b) search b :=
  bounded _ _ _ (by simp [rank])

theorem back (m : Move q b t c) (hq : q ≠ outside) (h : ¬ Wins π n t c) :
    ¬ Wins π (n+1) q b := by
  intro w
  exact h ((w.resolve_left hq).2.2 t c m)

/-- The bound is sharp against a single path with all its delay in the quiet state. -/
theorem optimal (π : Phase → List Act) (b : Nat) : ¬ Wins π (6 + b) search b := by
  have slow (k : Nat) : ¬ Wins π (k+3) quiet k := by
    induction k with
    | zero =>
      apply back .more (by decide)
      apply back .restored (by decide)
      apply back .reunited (by decide)
      simp [Wins]
    | succ k ih => exact back .waitQuiet (by decide) ih
  rw [Nat.add_comm]
  exact back .found (by decide) (back .answered (by decide) (back .led (by decide) (slow b)))

/-- Remove bounded progress. Even an infinite run satisfying each local
    visitor duty can stutter in the same shelter forever. -/
def unboundedStep (q t : Phase) : Prop :=
  (∃ b c, Move q b t c) ∨ (q = quiet ∧ t = quiet) ∨ (q = excess ∧ t = excess)

def stalled : Nat → Phase
  | 0 => search | 1 => counter | 2 => escort | _+3 => quiet

theorem infinite_counterexample :
    stalled 0 = search ∧
    (∀ i, legal (stalled i) (perform (policy (stalled i))) = true ∧
      unboundedStep (stalled i) (stalled (i+1))) ∧
    ¬ ∃ i, stalled i = outside := by
  refine ⟨rfl, fun i => ⟨legal_policy _, ?_⟩, ?_⟩
  · match i with
    | 0 => exact Or.inl ⟨0, 0, .found⟩
    | 1 => exact Or.inl ⟨0, 0, .answered⟩
    | 2 => exact Or.inl ⟨0, 0, .led⟩
    | _+3 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rintro ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | _+3 => simp [stalled] at hi

/-- In this response game an illegal step loses, and the environment
    may decline to make progress no matter which legal plan was selected. -/
def guaranteesExit (π : Nat → Phase → List Act) : Prop :=
  ∀ path : Nat → Phase, path 0 = search →
    (∀ i, unboundedStep (path i) (path (i+1))) →
    (∀ i, legal (path i) (perform (π i (path i))) = true) ∧ ∃ i, path i = outside

theorem no_unconditional_strategy (π : Nat → Phase → List Act) : ¬ guaranteesExit π := by
  intro win
  obtain ⟨start, run, never⟩ := infinite_counterexample
  exact never (win stalled start (fun i => (run i).2)).2

end Zoo.Rescue
