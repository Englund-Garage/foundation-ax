import QITFoundation.Native.Bridge.NC
import Lean.Util.CollectAxioms

/-!
# Axioms of the Bridge lemmas, plus definitional equality of native vs AxQMLib definitions

For each `QITFoundation.Native.Bridge.*_bridge` lemma: its axioms.
For each `def` among the native constants: whether the native body and the AxQMLib body are
definitionally equal (`isDefEq` on the unfolded constants), printed as `bridge_value_eq`.

Run: `lake env lean scripts/native-nc/NativeNCBridgeAxioms.lean`.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut lemmas : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (`QITFoundation.Native.Bridge).isPrefixOf n && !n.isInternal then lemmas := lemmas.push n
  lemmas := lemmas.qsort (·.toString < ·.toString)
  let mut bad := 0
  for n in lemmas do
    let axs ← liftCoreM (collectAxioms n)
    let ok := axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
    if !ok then bad := bad + 1
    IO.println s!"{n} | axioms {axs.toList} | {if ok then "ok" else "FAIL"}"
  IO.println s!"bridge axioms: {lemmas.size} lemmas; violations: {bad}"
  -- definitional equality of bodies
  let mut defs : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if (`QITFoundation.Native.NC).isPrefixOf m && !n.isInternal then
        if let .defnInfo _ := ci then
          let rel := n.replacePrefix `QITFoundation.Native .anonymous
          let ax := `AxQM ++ rel
          if env.contains ax then defs := defs.push (n, ax)
  let mut neq := 0
  for (n, ax) in defs.qsort (·.1.toString < ·.1.toString) do
    let eq ← liftTermElabM do
      let a ← Lean.Meta.mkConstWithFreshMVarLevels n
      let b ← Lean.Meta.mkConstWithFreshMVarLevels ax
      Lean.Meta.isDefEq a b
    if !eq then neq := neq + 1
    IO.println s!"bridge_value_eq {n} = {ax} : {eq}"
  IO.println s!"bridge_value_eq: {defs.size} native defs compared; not definitionally equal: {neq}"
  if bad > 0 || neq > 0 then throwError "bridge check FAILED" else IO.println "bridge: OK"
