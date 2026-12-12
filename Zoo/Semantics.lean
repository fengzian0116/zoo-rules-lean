import Zoo.Data

namespace Zoo

abbrev View := Key → Bool
abbrev Plan := Act → Bool

def observe (xs : List Key) : View := fun k => xs.contains k
def perform (xs : List Act) : Plan := fun a => xs.contains a

def applies (r : Rule) (who : Role) (v : View) : Bool :=
  (r.role == who || (r.role == .staff && who != .visitor)) &&
  r.yes.all v && r.no.all (fun k => !(v k))

def conforms (r : Rule) (p : Plan) : Bool :=
  r.must.all p && r.ban.all (fun a => !(p a))

def obey (rs : List Rule) (who : Role) (v : View) (p : Plan) : Bool :=
  rs.all fun r => !applies r who v || conforms r p

def selects (prefixes : List String) : List Rule :=
  catalogue.filter fun r => prefixes.any fun s => r.code.startsWith s

def consistent (r : Rule) : Bool :=
  applies r r.role (observe r.yes) &&
  conforms r (perform r.must) &&
  r.may.all (fun a => !r.ban.contains a) &&
  r.says.all (fun k => !r.denies.contains k) &&
  !(r.must.isEmpty && r.ban.isEmpty && r.may.isEmpty && r.says.isEmpty && r.denies.isEmpty)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Each numbered reference occurs in the required order, plus the door preamble. -/
theorem coverage :
    ((catalogue.map Rule.code).eraseDups.filter (· != "A00")) = sourceIDs ∧
    sourceIDs.length = 97 ∧ (catalogue.map Rule.code).contains "A00" = true := by
  decide +kernel

theorem all_rows_pass : catalogue.all consistent = true := by decide +kernel

/-- Every individual branch can be triggered and met; this is deliberately local. -/
theorem row_witness (r : Rule) (hr : r ∈ catalogue) :
    ∃ v p, applies r r.role v = true ∧ conforms r p = true := by
  have h := List.all_eq_true.mp all_rows_pass r hr
  simp only [consistent, Bool.and_eq_true] at h
  exact ⟨observe r.yes, perform r.must, h.1.1.1.1, h.1.1.1.2⟩

theorem impossible (r s : Rule) (a : Act)
    (hr : a ∈ r.must) (hs : a ∈ s.ban) :
    ∀ p, ¬ (conforms r p = true ∧ conforms s p = true) := by
  intro p h
  have h₁ := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.1).1 a hr
  have h₂ := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.2).2 a hs
  simp [h₁] at h₂

/-- A concrete trigger for any pair whose positive guards are compatible. -/
def joint (r s : Rule) : View := observe (r.yes ++ s.yes)

def overlap (r s : Rule) : Bool :=
  [.visitor, .blue, .red, .director].any fun who =>
    applies r who (joint r s) && applies s who (joint r s)

/-- Negative obligations only. A permission is not an order. -/
def clash (r s : Rule) : List Act :=
  if overlap r s then r.must.filter (fun a => s.ban.contains a) else []

/-- Positive testimony and negative testimony, not deontic inconsistency. -/
def dissent (r s : Rule) : List Key :=
  if overlap r s then r.says.filter (fun k => s.denies.contains k) else []

theorem clash_sound {r s : Rule} {a : Act} (h : a ∈ clash r s) :
    (∃ who, applies r who (joint r s) = true ∧ applies s who (joint r s) = true) ∧
    ∀ p, ¬ (conforms r p = true ∧ conforms s p = true) := by
  unfold clash at h
  split at h
  · rename_i hguard
    obtain ⟨who, _, hw⟩ := List.any_eq_true.mp hguard
    obtain ⟨hr, hs⟩ := List.mem_filter.mp h
    exact ⟨⟨who, Bool.and_eq_true_iff.mp hw⟩, impossible r s a hr (by simpa using hs)⟩
  · simp at h

end Zoo
