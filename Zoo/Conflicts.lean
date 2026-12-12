import Zoo.Semantics

namespace Zoo.Conflicts

/- The quantified statements below use the complete numbered rules. The
   kernel checks membership of the conflicting rows in each selected list. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem active {rs : List Rule} {who : Role} {v : View} {p : Plan}
    (ok : obey rs who v p = true) (r : Rule) (mem : r ∈ rs)
    (trigger : applies r who v = true) : conforms r p = true := by
  have clause := List.all_eq_true.mp ok r mem
  simpa only [trigger, Bool.not_true, Bool.false_or] using clause

/-- With the door notice in force, no choice of occupancy and plan resolves
    the entry instructions. This does not assume the door's claim of vacancy. -/
theorem door_no_plan (v : View) (read : v .readDoor = true)
    (atDoor : v .atAquariumDoor = true) :
    ∀ p, obey (selects ["A01", "I01", "N04"]) .visitor v p ≠ true := by
  intro p ok
  have mustEnter := active ok a01_1 (by decide +kernel) (by simp [applies, a01_1, read, atDoor])
  cases occupied : v .aquariumOccupied with
  | false =>
      have emptyBan := active ok n04_1 (by decide +kernel) (by simp [applies, n04_1, occupied])
      exact impossible a01_1 n04_1 .enterAquarium (by simp [a01_1]) (by simp [n04_1])
        p ⟨mustEnter, emptyBan⟩
  | true =>
      have occupiedBan := active ok i01_1 (by decide +kernel) (by simp [applies, i01_1, occupied])
      exact impossible a01_1 i01_1 .enterAquarium (by simp [a01_1]) (by simp [i01_1])
        p ⟨mustEnter, occupiedBan⟩

/-- Occupancy may vary across these three deletion witnesses, but the visitor
    remains at the door and has read the notice in every witness. -/
def doorWitness (codes : List String) (occupied : Bool) : Prop :=
  ∃ v p, v Key.readDoor = true ∧ v Key.atAquariumDoor = true ∧
    v Key.aquariumOccupied = occupied ∧ obey (selects codes) .visitor v p = true

theorem door_minimal :
    doorWitness ["I01", "N04"] false ∧
    doorWitness ["A01", "N04"] true ∧
    doorWitness ["A01", "I01"] false := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨observe [.readDoor, .atAquariumDoor], perform [], by decide +kernel⟩
  · exact ⟨observe [.readDoor, .atAquariumDoor, .aquariumOccupied],
      perform [.enterAquarium, .wearBlack, .changeUniform], by decide +kernel⟩
  · exact ⟨observe [.readDoor, .atAquariumDoor],
      perform [.enterAquarium, .wearBlack, .changeUniform], by decide +kernel⟩

/-- A blackout inside the director's thirteen-hour confinement orders both
    leaving and not leaving in this step. No priority is silently introduced. -/
theorem office_no_plan (v : View) (outage : v .officeBlackout = true)
    (confined : v .afterOfficeBreach = true) :
    ∀ p, obey (selects ["D08", "D14"]) .director v p ≠ true := by
  intro p ok
  have leave := active ok d08_2 (by decide +kernel) (by simp [applies, d08_2, outage])
  have stay := active ok d14_1 (by decide +kernel) (by simp [applies, d14_1, confined])
  exact impossible d08_2 d14_1 .leaveOffice (by simp [d08_2]) (by simp [d14_1])
    p ⟨leave, stay⟩

/-- A05 conflicts with V08 even if no laughter has been heard. -/
theorem feeding_no_plan (v : View) (read : v .readDoor = true)
    (followed : v .followedMap = true) (here : v .inRabbit = true)
    (unfed : v .stripFed = false) :
    ∀ p, obey (selects ["V08", "A05"]) .visitor v p ≠ true := by
  intro p ok
  have feed := active ok a05_3 (by decide +kernel) (by simp [applies, a05_3, read, followed, here, unfed])
  have ban := active ok v08_1 (by decide +kernel) rfl
  exact impossible a05_3 v08_1 .feedRabbit (by simp [a05_3]) (by simp [v08_1]) p ⟨feed, ban⟩

/-- Even removing V08 leaves a second conflict with the enduring V09 duty. -/
theorem strip_no_plan (v : View) (read : v .readDoor = true)
    (followed : v .followedMap = true) (here : v .inRabbit = true)
    (unfed : v .stripFed = false) (hold : v .stripDuty = true)
    (inside : v .outsideZoo = false) :
    ∀ p, obey (selects ["V09", "A05"]) .visitor v p ≠ true := by
  intro p ok
  have feed := active ok a05_3 (by decide +kernel) (by simp [applies, a05_3, read, followed, here, unfed])
  have keep := active ok v09_3 (by decide +kernel) (by simp [applies, v09_3, hold, inside])
  exact impossible a05_3 v09_3 .surrenderStrip (by simp [a05_3]) (by simp [v09_3])
    p ⟨feed, keep⟩

/-- Removing clauses cannot invalidate a plan which met the larger list. -/
private theorem restrictPlan {smaller larger : List Rule} {who : Role} {v : View} {p : Plan}
    (sub : smaller ⊆ larger) (ok : obey larger who v p = true) :
    obey smaller who v p = true :=
  List.all_eq_true.mpr fun r hr => List.all_eq_true.mp ok r (sub hr)

/-- Fix the same observations for all three deletions. Only dropping A05
    permits compliance within this triple; this does not rank other sources. -/
theorem rabbit_repair :
    let v := observe [.readDoor, .followedMap, .inRabbit, .rabbitLaughter, .stripDuty]
    (∀ p, obey (selects ["V08", "V09", "A05"]) .visitor v p ≠ true) ∧
    (∀ p, obey (selects ["V09", "A05"]) .visitor v p ≠ true) ∧
    (∀ p, obey (selects ["V08", "A05"]) .visitor v p ≠ true) ∧
    obey (selects ["V08", "V09"]) .visitor v (perform [.tearStrip, .holdStrip]) = true := by
  intro v
  have ban := feeding_no_plan v rfl rfl rfl rfl
  have keep := strip_no_plan v rfl rfl rfl rfl rfl rfl
  refine ⟨?_, keep, ban, ?_⟩
  · intro p ok
    exact ban p (restrictPlan (by decide +kernel) ok)
  · unfold v
    decide +kernel

/-- B15 cancels every B06/B07 branch, including their factual preamble. -/
theorem bite_exception (v : View) (survived : v .normalLionBiteSurvived = true) :
    (selects ["B06", "B07"]).all (fun r => !applies r .blue v) = true ∧
    applies b15_3 .blue v = true := by
  rw [show selects ["B06", "B07"] = [b06_1, b06_2, b07_1] by decide +kernel]
  simp [applies, b06_1, b06_2, b07_1, b15_3, survived]

end Zoo.Conflicts
