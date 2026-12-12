import Zoo

open Zoo

def showRule (r : Rule) : IO Unit := do
  IO.println s!"{r.code} {repr r.role} +{repr r.yes} -{repr r.no}"
  IO.println s!"  must={repr r.must} ban={repr r.ban} may={repr r.may}"
  IO.println s!"  says={repr r.says} denies={repr r.denies}"

def main (args : List String) : IO Unit := do
  if !args.isEmpty then
    let rs := selects args
    if rs.isEmpty then
      throw <| IO.userError "No matching code. Try: lake exe audit V10 V11"
    for r in rs do showRule r
    return
  IO.println s!"{sourceIDs.length} numbered rules + A00, {catalogue.length} branches"
  IO.println s!"Local witnesses: {catalogue.all consistent}"
  let edges := Scan.hits catalogue
  IO.println s!"{edges.length} directed action conflicts (must, forbid, action)"
  for (r, s, a) in edges do IO.println s!"  {r} / {s}   {repr a}"
  IO.println "Opposing reports (positive, negative, topic)"
  for (r, s, k) in Scan.disputes catalogue do IO.println s!"  {r} / {s}   {repr k}"
  IO.println s!"One minimum cover: {repr Scan.six}"
  IO.println "Rescue policy (conditional on response and eventual release)"
  for q in [Rescue.Phase.search, .counter, .escort, .quiet, .excess, .four, .gate, .outside] do
    let plan := Rescue.policy q
    let ok := Rescue.legal q (perform plan)
    let revised := obey Protocol.revised .visitor (observe (Rescue.sights q)) (perform plan)
    IO.println s!"  {repr q}: {repr plan}  V={ok} revised={revised}"
