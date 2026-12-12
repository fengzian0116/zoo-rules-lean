import Zoo.Semantics

namespace Zoo.Scan

abbrev Hit := String × String × Act
abbrev Dispute := String × String × Key

/-- Index the output by the ordered source pair and the disputed action. -/
def hits (rs : List Rule) : List Hit :=
  rs.flatMap fun r => if r.must.isEmpty then [] else
    rs.flatMap fun s => if s.ban.isEmpty then [] else
      (clash r s).map fun a => (r.code, s.code, a)

def disputes (rs : List Rule) : List Dispute :=
  rs.flatMap fun r => if r.says.isEmpty then [] else
    rs.flatMap fun s => if s.denies.isEmpty then [] else
      (dissent r s).map fun k => (r.code, s.code, k)

def expected : List Hit := [
  ("V02", "A05", .takeLeft),
  ("V10", "A02", .goLions),
  ("V10", "V11", .leaveLions),
  ("V14", "A02", .goLions),
  ("A01", "V07", .enterAquarium),
  ("A01", "N04", .enterAquarium),
  ("A01", "I01", .enterAquarium),
  ("A01", "H03", .changeUniform),
  ("A05", "V08", .feedRabbit),
  ("A05", "V09", .surrenderStrip),
  ("A05", "V02", .takeRight),
  ("N05", "I02", .eatGoat),
  ("D08", "D14", .leaveOffice),
  ("D10", "D14", .leaveOffice)]

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem scan_exact : hits catalogue = expected := by decide +kernel

theorem reports_exact : disputes catalogue =
    [("A05", "H11", .apeExit), ("I09", "V06", .aquariumExists)] := by decide +kernel

/-- Remove an entire numbered rule to cover each edge. This is a diagnostic
    benchmark. Deleting safety instructions is not our response policy. -/
def covers (xs : List String) (es : List Hit) : Bool :=
  es.all fun e => xs.contains e.1 || xs.contains e.2.1

def six : List String := ["A01", "A05", "A02", "V11", "N05", "D14"]

theorem six_suffice : covers six (hits catalogue) = true ∧ six.length = 6 := by
  rw [scan_exact]
  decide

/-- Each chosen row hits at most one of six vertex-disjoint witness edges. -/
def matching : List (String × String) :=
  [("A01","N04"), ("A05","V08"), ("V10","V11"), ("V14","A02"),
   ("N05","I02"), ("D08","D14")]

def endpoints (pairs : List (String × String)) :=
  pairs.flatMap (fun z => [z.1, z.2])

private theorem packing_bound (pairs : List (String × String)) (xs : List String)
    (disj : (endpoints pairs).Nodup)
    (h : ∀ e ∈ pairs, e.1 ∈ xs ∨ e.2 ∈ xs) : pairs.length ≤ xs.length := by
  induction pairs generalizing xs with
  | nil => simp
  | cons e tail ih =>
    simp only [endpoints, List.flatMap_cons, List.cons_append, List.nil_append,
               List.nodup_cons, List.mem_cons, not_or] at disj
    obtain ⟨a, ha, absent⟩ : ∃ a, a ∈ xs ∧ a ∉ endpoints tail := by
      rcases h e (by simp) with h₁ | h₂
      · exact ⟨e.1, h₁, disj.1.2⟩
      · exact ⟨e.2, h₂, disj.2.1⟩
    have rest : ∀ f ∈ tail, f.1 ∈ xs.erase a ∨ f.2 ∈ xs.erase a := by
      intro f hf
      have ne : f.1 ≠ a ∧ f.2 ≠ a := by
        constructor <;> intro heq <;> apply absent <;>
          exact List.mem_flatMap.mpr ⟨f, hf, by simp [heq]⟩
      simpa [List.mem_erase_of_ne ne.1, List.mem_erase_of_ne ne.2] using h f (by simp [hf])
    have bound := ih (xs.erase a) disj.2.2 rest
    have short := List.length_erase_of_mem ha
    have pos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem six_necessary (xs : List String) (h : covers xs (hits catalogue) = true) :
    6 ≤ xs.length := by
  rw [scan_exact] at h
  apply packing_bound matching xs (by decide)
  intro e he
  have witness : ∃ a, (e.1, e.2, a) ∈ expected := by
    simp [matching] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.enterAquarium, by decide⟩
    · exact ⟨.feedRabbit, by decide⟩
    · exact ⟨.leaveLions, by decide⟩
    · exact ⟨.goLions, by decide⟩
    · exact ⟨.eatGoat, by decide⟩
    · exact ⟨.leaveOffice, by decide⟩
  obtain ⟨a, ha⟩ := witness
  simpa using List.all_eq_true.mp h (e.1, e.2, a) ha

end Zoo.Scan
