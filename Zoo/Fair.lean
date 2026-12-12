import Zoo.Rescue

namespace Zoo.Rescue

open Phase

/-- A completed run is padded with copies of the terminal phase. No waiting
credit or upper bound on the number of consecutive equal steps is supplied. -/
def streamStep (q t : Phase) : Prop :=
  unboundedStep q t ∨ (q = outside ∧ t = outside)

def Run (path : Nat → Phase) : Prop :=
  ∀ i, streamStep (path i) (path (i + 1))

def stays (path : Nat → Phase) (q : Phase) : Prop :=
  ∃ i, ∀ j ≥ i, path j = q

def Fair (path : Nat → Phase) : Prop :=
  ¬ stays path quiet ∧ ¬ stays path excess

theorem legal_run {path : Nat → Phase} (h : Run path) (i : Nat) :
    legal (path i) (perform (policy (path i))) = true ∧
    streamStep (path i) (path (i + 1)) :=
  ⟨legal_policy _, h i⟩

theorem progress_or_loop {q t : Phase} (h : streamStep q t) :
    rank t < rank q ∨ (q = t ∧ (q = quiet ∨ q = excess ∨ q = outside)) := by
  rcases h with (⟨b, c, m⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · cases m <;> simp [rank]
  all_goals simp

/-- Among the ranks occurring on a run, a minimum is attained. -/
private theorem attains_min (f : Nat → Nat) : ∃ i, ∀ j, f i ≤ f j := by
  suffices aux : ∀ n i, f i ≤ n → ∃ k, ∀ j, f k ≤ f j from aux (f 0) 0 (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun i hi => ⟨i, fun j => Nat.le_trans hi (Nat.zero_le _)⟩
  | succ n ih =>
    intro i hi
    by_cases h : ∃ j, f j ≤ n
    · obtain ⟨j, hj⟩ := h
      exact ih j hj
    · refine ⟨i, fun j => ?_⟩
      have hn : ¬ f j ≤ n := fun hle => h ⟨j, hle⟩
      omega

/-- At a minimum observed rank, no future step can change the phase. -/
private theorem constant_tail {path : Nat → Phase} (h : Run path)
    (i : Nat) (hm : ∀ j, rank (path i) ≤ rank (path j)) :
    stays path (path i) := by
  refine ⟨i, fun j hj => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases progress_or_loop (h (i + n)) with lt | ⟨eq, _⟩
    · rw [ih] at lt
      exact (Nat.not_lt.mpr (hm _) lt).elim
    · exact eq.symm.trans ih

theorem terminal_trichotomy {path : Nat → Phase} (h : Run path) :
    stays path quiet ∨ stays path excess ∨ stays path outside := by
  obtain ⟨i, hm⟩ := attains_min (fun j => rank (path j))
  have tail := constant_tail h i hm
  rcases progress_or_loop (h i) with lt | ⟨_, hq⟩
  · exact (Nat.not_lt.mpr (hm _) lt).elim
  · rcases hq with e | e | e
    · exact Or.inl (e ▸ tail)
    · exact Or.inr (Or.inl (e ▸ tail))
    · exact Or.inr (Or.inr (e ▸ tail))

private theorem unique_tail {path : Nat → Phase} {q t : Phase}
    (a : stays path q) (b : stays path t) : q = t := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  exact (hi (max i j) (Nat.le_max_left _ _)).symm.trans (hj _ (Nat.le_max_right i j))

/-- Fairness excludes exactly the two nonterminal constant tails. It is a
property of one run, with no bound shared by all runs. -/
theorem exit_iff_fair {path : Nat → Phase} (h : Run path) :
    (∃ i, path i = outside) ↔ Fair path := by
  constructor
  · rintro ⟨i, hi⟩
    have tail : stays path outside := by
      have hm : ∀ j, rank (path i) ≤ rank (path j) := by
        intro j
        rw [hi]
        exact Nat.zero_le _
      simpa only [hi] using constant_tail h i hm
    constructor <;> intro bad <;> cases unique_tail tail bad
  · rintro ⟨hq, he⟩
    obtain ⟨i, hi⟩ := ((terminal_trichotomy h).resolve_left hq).resolve_left he
    exact ⟨i, hi i (Nat.le_refl _)⟩

/-- An arbitrary finite delay before the roar, followed by a normal exit. -/
def delayed (d : Nat) : Nat → Phase
  | 0 => search
  | 1 => counter
  | 2 => escort
  | n + 3 => if n ≤ d then quiet else if n = d + 1 then four
             else if n = d + 2 then gate else outside

theorem delayed_run (d : Nat) : Run (delayed d) := by
  intro i
  match i with
  | 0 => exact Or.inl (Or.inl ⟨0, 0, .found⟩)
  | 1 => exact Or.inl (Or.inl ⟨0, 0, .answered⟩)
  | 2 =>
    have h : streamStep escort quiet := Or.inl (Or.inl ⟨0, 0, .led⟩)
    simpa [delayed] using h
  | n + 3 =>
    have waitQ : streamStep quiet quiet := Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have roarQ : streamStep quiet four := Or.inl (Or.inl ⟨0, 0, .roar⟩)
    have meet : streamStep four gate := Or.inl (Or.inl ⟨0, 0, .reunited⟩)
    have exit : streamStep gate outside := Or.inl (Or.inl ⟨0, 0, .exited⟩)
    have done : streamStep outside outside := Or.inr ⟨rfl, rfl⟩
    simp only [delayed]
    grind

theorem no_uniform_fair_bound (d : Nat) :
    ∃ path, path 0 = search ∧ Run path ∧ Fair path ∧ ∀ i ≤ d, path i ≠ outside := by
  refine ⟨delayed d, rfl, delayed_run d, (exit_iff_fair (delayed_run d)).mp
    ⟨d + 3 + 3, ?_⟩, ?_⟩
  · simp only [delayed]
    grind
  · intro i hi
    match i with
    | 0 | 1 | 2 => simp [delayed]
    | n + 3 => simp [delayed, show n ≤ d by omega]

end Zoo.Rescue
