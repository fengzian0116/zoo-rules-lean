import Zoo.Joint
import Zoo.Scan

namespace Zoo.Repair

open Zoo.Scan

/-- All branches with the same source identifier are removed together. -/
def remaining (rs : List Rule) (xs : List String) : List Rule :=
  rs.filter fun r => !xs.contains r.code

theorem mem_remaining {rs : List Rule} {xs : List String} {r : Rule} :
    r ∈ remaining rs xs ↔ r ∈ rs ∧ r.code ∉ xs := by
  simp [remaining]

/-- Skipping rows with empty positive or negative action lists in the scan
does not discard any conflict. Multiple branches may give the same edge. -/
theorem hit_iff {rs : List Rule} {e : Hit} :
    e ∈ hits rs ↔
      ∃ r ∈ rs, ∃ s ∈ rs, ∃ a ∈ clash r s, (r.code, s.code, a) = e := by
  unfold hits
  constructor
  · intro h
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
    split at h
    · simp at h
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    split at h
    · simp at h
    exact ⟨r, hr, s, hs, List.mem_map.mp h⟩
  · rintro ⟨r, hr, s, hs, a, ha, rfl⟩
    have both : a ∈ r.must ∧ a ∈ s.ban := by
      unfold clash at ha
      split at ha
      · simpa using ha
      · simp at ha
    refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
    split
    · rename_i hm
      have := both.1
      simp [List.isEmpty_iff.mp hm] at this
    refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
    split
    · rename_i hb
      have := both.2
      simp [List.isEmpty_iff.mp hb] at this
    exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-- The cover criterion is equivalent to a plan at every decision.
The witness plan is allowed to depend on the role and on the observation. -/
theorem repair_iff (rs : List Rule) (xs : List String) :
    (∀ who : Role, who ≠ .staff → ∀ v : View, ∃ p, obey (remaining rs xs) who v p = true) ↔
      covers xs (hits rs) = true := by
  rw [all_views_iff]
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨r, hr, s, hs, a, ha, rfl⟩ := hit_iff.mp he
    change (xs.contains r.code || xs.contains s.code) = true
    by_cases xr : r.code ∈ xs
    · simp [xr]
    by_cases xs' : s.code ∈ xs
    · simp [xs']
    exact (h r (mem_remaining.mpr ⟨hr, xr⟩) s (mem_remaining.mpr ⟨hs, xs'⟩) a ha).elim
  · intro h r hr s hs a ha
    obtain ⟨hr, nr⟩ := mem_remaining.mp hr
    obtain ⟨hs, ns⟩ := mem_remaining.mp hs
    have edge : (r.code, s.code, a) ∈ hits rs := hit_iff.mpr ⟨r, hr, s, hs, a, ha, rfl⟩
    have hit := List.all_eq_true.mp h _ edge
    simp [nr, ns] at hit

theorem six_sufficient :
    six.length = 6 ∧
    ∀ who : Role, who ≠ .staff → ∀ v : View, ∃ p, obey (remaining catalogue six) who v p = true :=
  ⟨six_suffice.2, (repair_iff catalogue six).mpr six_suffice.1⟩

theorem at_least_six (xs : List String)
    (h : ∀ who : Role, who ≠ .staff → ∀ v : View,
      ∃ p, obey (remaining catalogue xs) who v p = true) :
    6 ≤ xs.length :=
  six_necessary xs ((repair_iff catalogue xs).mp h)

/-- Repeating a source identifier never counts as deleting another rule. -/
theorem at_least_six_distinct (xs : List String)
    (h : ∀ who : Role, who ≠ .staff → ∀ v : View,
      ∃ p, obey (remaining catalogue xs) who v p = true) :
    6 ≤ xs.eraseDups.length := by
  have same : remaining catalogue xs.eraseDups = remaining catalogue xs := by
    unfold remaining
    congr 1
    funext r
    simp
  apply at_least_six
  rwa [same]

end Zoo.Repair
