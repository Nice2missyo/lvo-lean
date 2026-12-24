import MathProject

/-! Recheck the manuscript results and reject untrusted dependencies
in any declaration imported from this project. -/
open Lean LVO.Paper

#print axioms model_error_bounds
#print axioms Model.fw
#print axioms alm_convergence
#print axioms History.violation_summability
#print axioms History.long_rejection_blocks
#print axioms rejected_step_bound
#print axioms Run.Rules.outer_convergence

run_cmd do
  let header := (← getEnv).header
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for modName in header.moduleNames, data in header.moduleData do
    if (`MathProject).isPrefixOf modName then
      modules := modules + 1
      for decl in data.constNames do
        count := count + 1
        for dep in ← collectAxioms decl do
          unless allowed.contains dep do
            throwError "{decl} in {modName} depends on {dep}"
  if count == 0 then throwError "No project declarations checked"
  logInfo m!"Checked {count} declarations across {modules} project modules."
