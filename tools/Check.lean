import Zoo

/- Run after lake build with lake env lean tools/Check.lean. -/
#print axioms Zoo.coverage
#print axioms Zoo.branch_count
#print axioms Zoo.row_witness
#print axioms Zoo.satisfiable_iff
#print axioms Zoo.all_views_iff
#print axioms Zoo.Scan.scan_exact
#print axioms Zoo.Scan.reports_exact
#print axioms Zoo.Repair.six_sufficient
#print axioms Zoo.Repair.at_least_six_distinct
#print axioms Zoo.Conflicts.door_no_plan
#print axioms Zoo.Conflicts.door_minimal
#print axioms Zoo.Conflicts.rabbit_repair
#print axioms Zoo.Conflicts.office_no_plan
#print axioms Zoo.Conflicts.bite_exception
#print axioms Zoo.Clock.strict_gap
#print axioms Zoo.Clock.inclusive_no_gap
#print axioms Zoo.Clock.late_reception_iff
#print axioms Zoo.Clock.shop_iff
#print axioms Zoo.Rescue.roar_alone_insufficient
#print axioms Zoo.Rescue.three_lion_gap
#print axioms Zoo.Rescue.undershoot_after_excess
#print axioms Zoo.Protocol.revised_satisfiable
#print axioms Zoo.Protocol.departure_iff
#print axioms Zoo.Protocol.count_test
#print axioms Zoo.Protocol.inclusive_blocks_four
#print axioms Zoo.Protocol.revised_legal
#print axioms Zoo.Protocol.staff_interface
#print axioms Zoo.Rescue.escape
#print axioms Zoo.Rescue.optimal
#print axioms Zoo.Rescue.infinite_counterexample
#print axioms Zoo.Rescue.no_unconditional_strategy
#print axioms Zoo.Rescue.exit_iff_fair
#print axioms Zoo.Rescue.no_uniform_fair_bound
