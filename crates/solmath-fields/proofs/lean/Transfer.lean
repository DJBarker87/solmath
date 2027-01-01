import Lean

/-!
For each theorem, replace the translated function constants in its elaborated
type. Constants from the shared Types module and the mathematical specification
remain unchanged. The kernel checks the new declaration against this type.
-/
open Lean Elab Term Tactic Meta

namespace CheckedTransfer

private def checkedName (n : Name) : Name :=
  n.replacePrefix `SolmathFields `SolmathFieldsChecked

elab "checked_statement% " old:ident : term => do
  let ci ← getConstInfo old.getId
  let env ← getEnv
  let result := ci.type.replace fun e => do
    let .const n us := e | none
    guard (!n.isInternal && (`SolmathFields).isPrefixOf n && env.contains (checkedName n))
    return .const (checkedName n) us
  return result

/-- Use exactly the function equalities occurring in the statement. -/
elab "transfer_from " old:ident : tactic => do
  let ty ← getMainTarget
  let mut rules := #[]
  for n in ty.getUsedConstants do
    if !n.isInternal && (`SolmathFieldsChecked).isPrefixOf n then
      rules := rules.push (mkIdent (n.replacePrefix `SolmathFieldsChecked `Refinement))
  if !rules.isEmpty then
    evalTactic (← `(tactic| simp only [$[$rules:ident],*]))
  evalTactic (← `(tactic| exact $old:ident))

/-- Check the coverage row against the actual elaborated theorem types. -/
elab "#covers " fn:ident " by " names:ident+ : command => do
  let mut found := false
  for id in names do
    let ci ← getConstInfo id.getId
    if ci.type.getUsedConstants.contains fn.getId then found := true
  unless found do throwError "no listed theorem mentions {fn.getId}"

end CheckedTransfer
