import QITFoundation
import Lean.Util.CollectAxioms

/-!
# Axiom audit

Every declaration defined in a `QITFoundation.*` module may depend only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). `sorryAx` (an unfinished proof) and
`Lean.ofReduceBool` (`native_decide`) fail the audit, as does any project-local `axiom`.
Postulates of quantum mechanics are not Lean axioms: they are the structures of AxQMLib
(`AxQM.QSystem`, `AxQM.State`, `AxQM.Evolution`, `AxQM.Measurement`, ...).

Run with `lake env lean scripts/AxiomAudit.lean`.
-/

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`QITFoundation).isPrefixOf m do continue
    if n.isInternal then continue
    if ci matches .axiomInfo _ then
      bad := bad.push (n, #[n])
      continue
    let axs ← collectAxioms n
    checked := checked + 1
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do bad := bad.push (n, extra)
  if bad.isEmpty then
    IO.println s!"axiom audit: OK, {checked} declarations, only propext/Classical.choice/Quot.sound"
  else
    for (n, a) in bad do IO.eprintln s!"axiom audit: {n} uses {a}"
    throwError s!"axiom audit FAILED: {bad.size} declarations"
