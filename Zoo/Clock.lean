import Zoo.Semantics

/-!
Minute-level refinement of the visitor rules. Entry is indexed by the minute
from midnight of the entry day. Reading time and total stay are elapsed minutes
since that entry, even when the visit crosses midnight. The inside notice is
read and the visitor is still inside at that decision. We do not assume that
the reception, entry and completion of reading coincide.
-/
namespace Zoo.Clock

structure Endpoints where
  include1600 : Bool
  include1601 : Bool

def strict : Endpoints := ⟨false, false⟩
def inclusive : Endpoints := ⟨true, true⟩

def early (e : Endpoints) (t : Nat) : Bool :=
  decide (t < 960) || (e.include1600 && t == 960)

def late (e : Endpoints) (t : Nat) : Bool :=
  decide (961 < t) || (e.include1601 && t == 961)

def inside (e : Endpoints) (t : Nat) (received : Bool) : View
  | .inAquarium | .readInside => true
  | .receivedByStaff => received
  | .enteredBefore1600 => early e t
  | .enteredAfter1601 => late e t
  | _ => false

/-- A plan cannot report a different duration from its trace. At the reading
decision, leaving immediately means exiting in that very minute. -/
def timedPlan (readAt stay : Nat) (p : Plan) : Plan
  | .leaveAquarium => decide (stay = readAt)
  | .stayAtMost30 => decide (stay ≤ 30)
  | .stayAtLeast240 => decide (240 ≤ stay)
  | a => p a

/-- I01's reception branch only. The pre-entry ban is a separate decision. -/
def admissible (e : Endpoints) (t : Nat) (received : Bool)
    (readAt stay : Nat) (p : Plan) : Prop :=
  readAt ≤ stay ∧
    obey [i01_2, i03_1, i04_1] .visitor (inside e t received) (timedPlan readAt stay p) = true

theorem admissible_iff (e : Endpoints) (t : Nat) (received : Bool)
    (readAt stay : Nat) (p : Plan) :
    admissible e t received readAt stay p ↔
      readAt ≤ stay ∧
      (received = true → p .makeExcuse = true ∧ stay = readAt) ∧
      (early e t = true → stay ≤ 30) ∧
      (late e t = true → 240 ≤ stay) := by
  simp [admissible, obey, applies, conforms, i01_2, i03_1, i04_1, inside, timedPlan]
  cases received <;> cases early e t <;> cases late e t <;> simp

def feasible (e : Endpoints) (t : Nat) (received : Bool) (readAt stay : Nat) : Prop :=
  ∃ p, admissible e t received readAt stay p

theorem feasible_iff (e : Endpoints) (t : Nat) (received : Bool) (readAt stay : Nat) :
    feasible e t received readAt stay ↔
      readAt ≤ stay ∧ (received = true → stay = readAt) ∧
      (early e t = true → stay ≤ 30) ∧ (late e t = true → 240 ≤ stay) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨a, b, c, d⟩ := (admissible_iff ..).mp h
    exact ⟨a, fun hrec => (b hrec).2, c, d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨perform [.makeExcuse], (admissible_iff ..).mpr
      ⟨a, fun hrec => ⟨rfl, b hrec⟩, c, d⟩⟩

theorem disjoint_bands (e : Endpoints) (t : Nat) :
    early e t = true → late e t = false := by
  simp [early, late]
  grind

/-- Exact existence test, including the case where reading itself took
longer than the early visitor's permitted stay. -/
theorem can_depart_iff (e : Endpoints) (t : Nat) (received : Bool) (readAt : Nat) :
    (∃ stay, feasible e t received readAt stay) ↔
      (early e t = true → readAt ≤ 30) ∧
      (late e t = true → received = true → 240 ≤ readAt) := by
  constructor
  · rintro ⟨stay, h⟩
    obtain ⟨hread, hnow, hshort, hlong⟩ := (feasible_iff ..).mp h
    exact ⟨fun he => Nat.le_trans hread (hshort he),
           fun hl hr => hnow hr ▸ hlong hl⟩
  · rintro ⟨hshort, hlong⟩
    by_cases hl : late e t = true
    · refine ⟨max readAt 240, (feasible_iff ..).mpr ⟨by omega, ?_, ?_, by omega⟩⟩
      · intro hr
        have := hlong hl hr
        omega
      · intro he
        exact absurd hl (by simp [disjoint_bands e t he])
    · exact ⟨readAt, (feasible_iff ..).mpr
        ⟨Nat.le_refl _, fun _ => rfl, hshort, fun h => (hl h).elim⟩⟩

/-- At which entry minutes do the two duration rules permit every length?
Here there is no reception and the notice is read on entry. -/
theorem unrestricted_iff (e : Endpoints) (t : Nat) :
    (∀ stay, feasible e t false 0 stay) ↔
      (t = 960 ∧ e.include1600 = false) ∨ (t = 961 ∧ e.include1601 = false) := by
  constructor
  · intro h
    have hshort := ((feasible_iff ..).mp (h 31)).2.2.1
    have hlong := ((feasible_iff ..).mp (h 0)).2.2.2
    simp [early, late] at hshort hlong
    grind
  · intro h stay
    rw [feasible_iff]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [early, late, h]

theorem strict_gap (t : Nat) :
    (∀ stay, feasible strict t false 0 stay) ↔ t = 960 ∨ t = 961 := by
  simp [unrestricted_iff, strict]

theorem inclusive_no_gap (t : Nat) : ¬ (∀ stay, feasible inclusive t false 0 stay) := by
  simp [unrestricted_iff, inclusive]

theorem late_reception_iff (t readAt stay : Nat) (ht : 962 ≤ t) :
    feasible strict t true readAt stay ↔ stay = readAt ∧ 240 ≤ readAt := by
  simp [feasible_iff, early, late, strict]
  omega

theorem late_conflict (t readAt : Nat) (ht : 962 ≤ t) (hr : readAt < 240) :
    ¬ ∃ stay, feasible strict t true readAt stay := by
  simp [late_reception_iff t readAt _ ht, Nat.not_le.mpr hr]

theorem late_reading_witness (t : Nat) (ht : 962 ≤ t) :
    feasible strict t true 240 240 :=
  (late_reception_iff t 240 240 ht).mpr ⟨rfl, Nat.le_refl _⟩

/-- V10 measures time to the nearest shop, not the duration of the rescue.
The first flag specifies whether the fifteenth minute is included. -/
def shopPlan (closed nearest : Bool) (elapsed : Nat) (p : Plan) : Plan
  | .reachNearestIn15 => nearest && (decide (elapsed < 15) || (closed && elapsed == 15))
  | a => p a

theorem shop_iff (v : View) (p : Plan) (closed nearest : Bool) (elapsed : Nat) :
    obey [v10_1] .visitor v (shopPlan closed nearest elapsed p) = true ↔
      (v .priorBreach = true → v .lostParty = true → v .lost = true →
       v .seekingShop = true → nearest = true ∧
       (elapsed < 15 ∨ (closed = true ∧ elapsed = 15))) := by
  simp [obey, v10_1, applies, conforms, shopPlan]
  grind

theorem fifteenth_minute (closed : Bool) (p : Plan) :
    obey [v10_1] .visitor (observe [.priorBreach, .lostParty, .lost, .seekingShop])
      (shopPlan closed true 15 p) = true ↔ closed = true := by
  rw [shop_iff]
  change (true = true → true = true → true = true → true = true →
    true = true ∧ (15 < 15 ∨ (closed = true ∧ 15 = 15))) ↔ _
  simp

end Zoo.Clock
