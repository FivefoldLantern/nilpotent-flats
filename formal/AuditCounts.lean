import Parameters
import Projections
import OffsetTotals
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Collect the dependencies of every new declaration, including the
calculation data. The main reduction is audited separately in Seven. -/
set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let extra : Array String := #["Population", "Parameters", "Marked", "Stabilizers", "OffsetCore", "ConstantRows", "Dir16912x0", "Dir16912x1", "Dir16912x2", "Dir16912x3", "Dir16912x4", "Dir16912x5", "Dir16912x6", "Dir16912x7", "Dir16912x8", "Dir16912x9", "Dir16912x10", "Dir16912x11", "Dir16912x12", "Dir16912x13", "Dir16912x14", "Dir16912x15", "Dir16912x16", "Dir16912x17", "Dir528x0", "Dir528x1", "Dir528x2", "Dir528x3", "Dir528x4", "Dir528x5", "Dir528x6", "Dir528x7", "Dir528x8", "Dir528x9", "Dir528x10", "Dir528x11", "Dir528x12", "Dir528x13", "Dir16400x0", "Dir16400x1", "Dir16400x2", "Projections", "Rows16912x0", "Rows16912x1", "Rows16912x2", "Rows16912x3", "Rows16912x4", "Rows16912x5", "Rows16912x6", "Rows16912x7", "Rows16912x8", "Rows16912x9", "Rows16912x10", "Rows16912x11", "Rows16912x12", "Rows16912x13", "Rows16912x14", "Rows16912x15", "Rows16912x16", "Rows16912x17", "Rows528x0", "Rows528x1", "Rows528x2", "Rows528x3", "Rows528x4", "Rows528x5", "Rows528x6", "Rows528x7Unit0", "Rows528x7Unit1", "Rows528x7Unit2", "Rows528x7Unit3", "Rows528x7Unit4", "Rows528x7Unit5", "Rows528x7Unit6", "Rows528x7Unit7", "Rows528x7Unit8", "Rows528x7Unit9", "Rows528x7Unit10", "Rows528x7Unit11", "Rows528x7Unit12", "Rows528x7Unit13", "Rows528x7Unit14", "Rows528x7", "Rows528x8", "Rows528x9", "Rows528x10", "Rows528x11", "Rows528x12", "Rows528x13", "Rows16400x0", "Rows16400x1Unit0", "Rows16400x1Unit1", "Rows16400x1Unit2", "Rows16400x1Unit3", "Rows16400x1Unit4", "Rows16400x1Unit5", "Rows16400x1Unit6", "Rows16400x1Unit7", "Rows16400x1Unit8", "Rows16400x1Unit9", "Rows16400x1Unit10", "Rows16400x1Unit11", "Rows16400x1Unit12", "Rows16400x1Unit13", "Rows16400x1Unit14", "Rows16400x1Unit15", "Rows16400x1Unit16", "Rows16400x1Unit17", "Rows16400x1Unit18", "Rows16400x1Unit19", "Rows16400x1Unit20", "Rows16400x1Unit21", "Rows16400x1Unit22", "Rows16400x1Unit23", "Rows16400x1Unit24", "Rows16400x1Unit25", "Rows16400x1Unit26", "Rows16400x1Unit27", "Rows16400x1Unit28", "Rows16400x1Unit29", "Rows16400x1Unit30", "Rows16400x1Unit31", "Rows16400x1Unit32", "Rows16400x1Unit33", "Rows16400x1Unit34", "Rows16400x1Unit35", "Rows16400x1Unit36", "Rows16400x1Unit37", "Rows16400x1Unit38", "Rows16400x1Unit39", "Rows16400x1Unit40", "Rows16400x1Unit41", "Rows16400x1Unit42", "Rows16400x1Unit43", "Rows16400x1Unit44", "Rows16400x1Unit45", "Rows16400x1Unit46", "Rows16400x1", "Rows16400x2Unit0", "Rows16400x2Unit1", "Rows16400x2Unit2", "Rows16400x2Unit3", "Rows16400x2Unit4", "Rows16400x2Unit5", "Rows16400x2Unit6", "Rows16400x2Unit7", "Rows16400x2Unit8", "Rows16400x2Unit9", "Rows16400x2Unit10", "Rows16400x2Unit11", "Rows16400x2Unit12", "Rows16400x2Unit13", "Rows16400x2Unit14", "Rows16400x2Unit15", "Rows16400x2Unit16", "Rows16400x2Unit17", "Rows16400x2", "OffsetTotals", "Rows528x10Case0", "Rows528x10Case1", "Rows528x10Case2", "Rows528x10Case3", "Rows528x10Case4", "Rows528x10Case5", "Rows528x10Case6", "Rows528x10Case7", "Rows528x10Case8"]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut seen : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless extra.contains mod.toString do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    for c in data.constants do
      decls := decls + 1
      if let .thmInfo _ := c then thms := thms + 1
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      for ax in ← collectAxioms c.name do
        unless allowed.contains ax do
          throwError "unexpected dependency {ax} in {c.name}"
        seen := seen.insert ax
    logInfo m!"checked {mod} ({data.constants.size} declarations)"
  if modules != 167 || thms == 0 then throwError "unexpected module count or empty audit"
  logInfo m!"PASS {modules} modules, {decls} declarations, {thms} theorems. Axioms {seen.toList}"
