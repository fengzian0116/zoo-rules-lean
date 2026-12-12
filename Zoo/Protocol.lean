import Zoo.Rescue
import Zoo.Repair

namespace Zoo.Protocol
open Rescue

/-- A proposed edit, not a quotation. Authorize the V10 departure only
    on an exact count and keep the visitor sheltered on every other count. -/
def releaseFour : Rule := { v10_7 with yes := .exactFour :: v10_7.yes }

def stayUnlessFour : Rule :=
  { v11_3 with code := "repair", yes := [.rescueDen], must := [.waitFour] }

def revised := stayUnlessFour :: visitorRules.map fun r =>
  if r = v10_7 then releaseFour else r

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem visitor_issue : Scan.hits visitorRules = [("V10", "V11", .leaveLions)] := by
  decide +kernel

theorem fixed : Scan.hits revised = [] := by decide +kernel

theorem revised_satisfiable (v : View) : ∃ p, obey revised .visitor v p = true := by
  apply (all_views_iff revised).mpr _ .visitor (by decide) v
  intro r hr s hs a ha
  have hit := (Repair.hit_iff (rs := revised) (e := (r.code, s.code, a))).mpr
    ⟨r, hr, s, hs, a, ha, rfl⟩
  simp [fixed] at hit

theorem revised_legal (q : Phase) :
    obey revised .visitor (observe (sights q)) (perform (policy q)) = true := by
  cases q <;> decide +kernel

theorem no_premature_departure (v : View) (p : Plan) (den : v .rescueDen = true)
    (ok : obey revised .visitor v p = true) (leaving : p .leaveLions = true) :
    v .exactFour = true := by
  cases h : v .exactFour with
  | true => rfl
  | false =>
    have active : applies stayUnlessFour .visitor v = true := by
      simp [applies, stayUnlessFour, v11_3, h, den]
    have row := obey_active ok (show stayUnlessFour ∈ revised from List.mem_cons_self) active
    simp [conforms, stayUnlessFour, v11_3, leaving] at row

/-- The shop and the den call for different staff actions. Neither
    instruction proves that a shop is staffed or that the count changes. -/
theorem staff_interface :
    obey (selects ["B10"]) .blue
      (observe [.helpRequested, .priorBreach, .lostParty, .escortingLostVisitor, .blackStaffIntervenes])
      (perform [.escortVisitorToLions, .handOverToLionStaff, .rejectBlackHelp, .ignoreBlack]) = true ∧
    obey (selects ["B11"]) .blue
      (observe [.extraLions, .firstLionApproaches, .firstLionSplashed])
      (perform [.showRabbitBlood, .splashFirstLion, .leaveLions]) = true := by decide +kernel

/-- The visitor has a blue escort and all visible lions are roaring.
    A previous excess may still impose a count hold. -/
def headcount (k : Nat) (held : Bool) : View
  | .rescueDen | .allRoar | .blueEscort | .stripDuty => true
  | .extraLions => decide (4 < k)
  | .exactFour => decide (k = 4)
  | .countHold => held
  | _ => false

theorem count_test (k : Nat) (held : Bool) :
    obey revised .visitor (headcount k held) (perform (policy .four)) = true ↔ k = 4 := by
  constructor
  · intro h
    have he := no_premature_departure _ _ rfl h (by decide)
    simpa [headcount] using he
  · rintro rfl
    cases held <;> decide +kernel

/-- Other observations may require additional actions. Nevertheless, given
    a coherent count, the decision to leave is fixed in *every* legal plan. -/
theorem departure_iff (v : View) (p : Plan)
    (den : v .rescueDen = true) (roar : v .allRoar = true)
    (blue : v .blueEscort = true)
    (coherent : v .exactFour = true → v .extraLions = false)
    (ok : obey revised .visitor v p = true) :
    p .leaveLions = true ↔ v .exactFour = true := by
  refine ⟨no_premature_departure v p den ok, ?_⟩
  intro four
  have active : applies releaseFour .visitor v = true := by
    simp [applies, releaseFour, v10_7, den, roar, four, coherent four, blue]
  have h := obey_active ok (show releaseFour ∈ revised by decide +kernel) active
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 .leaveLions (by decide)

/-- Alternate reading: the V11 trigger includes a count of exactly four.
    We keep the same immediate prohibition and compare the same plan. -/
def inclusiveTrigger (k : Nat) : View
  | .extraLions => decide (4 ≤ k)
  | key => headcount k false key

theorem inclusive_blocks_four (p : Plan)
    (ok : obey visitorRules .visitor (inclusiveTrigger 4) p = true) :
    p .leaveLions = false := by
  have h := obey_active ok (show v11_2 ∈ visitorRules by decide +kernel)
    (by decide +kernel)
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 .leaveLions (by decide)

end Zoo.Protocol
