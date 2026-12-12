import Zoo.Semantics

/-!
Completeness for the Boolean guard and independent-action language. These
lemmas concern a single decision. They do not assert that a joint view is
reachable, or that different action names can be realised on one timed trace.
-/
namespace Zoo

/-- Keeping precisely the positive observations of two active branches cannot
break a negative test: every retained observation was already true. -/
theorem joint_preserves {r s : Rule} {who : Role} {v : View}
    (hr : applies r who v = true) (hs : applies s who v = true) :
    applies r who (joint r s) = true ∧ applies s who (joint r s) = true := by
  simp only [applies, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hr hs ⊢
  have keep (k : Key) (hv : v k = false) : joint r s k = false := by
    have nr : k ∉ r.yes := fun h => by have := hr.1.2 k h; simp [hv] at this
    have ns : k ∉ s.yes := fun h => by have := hs.1.2 k h; simp [hv] at this
    simp [joint, observe, nr, ns]
  refine ⟨⟨⟨hr.1.1, ?_⟩, fun k hk => keep k (hr.2 k hk)⟩,
          ⟨⟨hs.1.1, ?_⟩, fun k hk => keep k (hs.2 k hk)⟩⟩
  · intro k hk
    simp [joint, observe, hk]
  · intro k hk
    simp [joint, observe, hk]

theorem overlap_complete {r s : Rule} {who : Role} {v : View}
    (concrete : who ≠ .staff)
    (hr : applies r who v = true) (hs : applies s who v = true) :
    overlap r s = true := by
  apply List.any_eq_true.mpr
  refine ⟨who, ?_, Bool.and_eq_true_iff.mpr (joint_preserves hr hs)⟩
  cases who <;> simp_all

theorem clash_complete {r s : Rule} {who : Role} {v : View} {a : Act}
    (concrete : who ≠ .staff)
    (hr : applies r who v = true) (hs : applies s who v = true)
    (positive : a ∈ r.must) (negative : a ∈ s.ban) :
    a ∈ clash r s := by
  simp [clash, overlap_complete concrete hr hs, positive, negative]

/-- Constructive union of all positive duties of the active rules. -/
def requiredPlan (rs : List Rule) (who : Role) (v : View) : Plan :=
  fun a => rs.any fun r => applies r who v && r.must.contains a

def activeConflict (rs : List Rule) (who : Role) (v : View) : Prop :=
  ∃ r ∈ rs, ∃ s ∈ rs, applies r who v = true ∧ applies s who v = true ∧
    ∃ a, a ∈ r.must ∧ a ∈ s.ban

theorem requiredPlan_iff {rs : List Rule} {who : Role} {v : View} {a : Act} :
    requiredPlan rs who v a = true ↔ ∃ r ∈ rs, applies r who v = true ∧ a ∈ r.must := by
  simp [requiredPlan, List.any_eq_true]

theorem obey_active {rs : List Rule} {who : Role} {v : View} {p : Plan}
    (h : obey rs who v p = true) {r : Rule} (hr : r ∈ rs)
    (ha : applies r who v = true) : conforms r p = true := by
  have hrow := List.all_eq_true.mp h r hr
  simpa [ha] using hrow

theorem requiredPlan_works {rs : List Rule} {who : Role} {v : View}
    (h : ¬ activeConflict rs who v) :
    obey rs who v (requiredPlan rs who v) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  by_cases active : applies s who v = true
  · simp only [active, Bool.not_true, Bool.false_or, conforms, Bool.and_eq_true,
      List.all_eq_true, Bool.not_eq_true']
    constructor
    · intro a ha
      exact requiredPlan_iff.mpr ⟨s, hs, active, ha⟩
    · intro a ha
      cases truth : requiredPlan rs who v a with
      | false => rfl
      | true =>
        obtain ⟨r, hr, ar, hpos⟩ := requiredPlan_iff.mp truth
        exact (h ⟨r, hr, s, hs, ar, active, a, hpos, ha⟩).elim
  · simp [active]

/-- Pairwise conflict checking is exact, even for an arbitrary list of rules.
The reverse implication produces a plan, rather than assuming one exists. -/
theorem satisfiable_iff (rs : List Rule) (who : Role) (v : View) :
    (∃ p, obey rs who v p = true) ↔ ¬ activeConflict rs who v := by
  constructor
  · rintro ⟨p, hp⟩ ⟨r, hr, s, hs, ar, as', a, hm, hb⟩
    exact impossible r s a hm hb p ⟨obey_active hp hr ar, obey_active hp hs as'⟩
  · exact fun h => ⟨requiredPlan rs who v, requiredPlan_works h⟩

/-- Lifting from one decision to every Boolean view exchanges the quantifiers
in the useful order: the plan may depend on who is acting and what they see. -/
theorem all_views_iff (rs : List Rule) :
    (∀ who : Role, who ≠ .staff → ∀ v : View, ∃ p, obey rs who v p = true) ↔
    (∀ r ∈ rs, ∀ s ∈ rs, ∀ a, a ∉ clash r s) := by
  constructor
  · intro hall r hr s hs a ha
    have bad := (clash_sound ha).2
    unfold clash at ha
    split at ha
    · rename_i hg
      obtain ⟨who, hm, hboth⟩ := List.any_eq_true.mp hg
      have hw : who ≠ .staff := by
        intro h
        simp [h] at hm
      obtain ⟨p, hp⟩ := hall who hw (joint r s)
      obtain ⟨ar, as'⟩ := Bool.and_eq_true_iff.mp hboth
      exact bad p ⟨obey_active hp hr ar, obey_active hp hs as'⟩
    · simp at ha
  · intro h who hw v
    apply (satisfiable_iff rs who v).mpr
    rintro ⟨r, hr, s, hs, ar, as', a, hm, hb⟩
    exact h r hr s hs a (clash_complete hw ar as' hm hb)

end Zoo
