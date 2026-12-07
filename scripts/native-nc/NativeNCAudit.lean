import QITFoundation.Native.NC
import Lean.Util.CollectAxioms

/-!
# Audit of the native N&C re-derivations (`QITFoundation.Native.*`)

Imports only `QITFoundation.Native.NC` (never the Bridge, never an `AxQM.NC.*` module on purpose).
Checks, and fails (`throwError`) if any check fails:

1. no module whose name starts with `AxQM.NC` is in the imported-module list of the environment;
2. every constant declared in a module under `QITFoundation.Native.NC`, private and auxiliary names
   included, has `Lean.collectAxioms` ⊆ {propext, Classical.choice, Quot.sound};
3. for every such non-internal constant, the transitive closure of its type and value references
   contains no constant declared in a module starting with `AxQM.NC`.

Run: `lake env lean scripts/native-nc/NativeNCAudit.lean`.
-/

open Lean Elab Command

def isNCModule (m : Name) : Bool := (`AxQM.NC).isPrefixOf m

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map (fun i => env.header.moduleNames[i.toNat]!)

def inNative (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => (`QITFoundation.Native).isPrefixOf m
  | none => false

def usedOf (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])

/-- Transitive closure (type + value references) of `root`, excluding `root`. -/
partial def depClosure (env : Environment) (root : Name) : NameSet :=
  go [root] {}
where
  go (stack : List Name) (seen : NameSet) : NameSet :=
    match stack with
    | [] => seen
    | n :: rest =>
      if seen.contains n then go rest seen
      else
        let seen := seen.insert n
        match env.find? n with
        | some ci => go ((usedOf ci).toList ++ rest) seen
        | none => go rest seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut fail := false
  -- 1. imported modules
  let ncMods := env.header.moduleNames.filter isNCModule
  IO.println s!"audit: imported AxQM.NC.* modules: {ncMods.size}"
  if ncMods.size > 0 then fail := true
  -- native constants
  let mut natives : Array Name := #[]
  for (n, _) in env.constants.toList do
    if inNative env n then natives := natives.push n
  natives := natives.qsort (·.toString < ·.toString)
  let mut badAx := 0
  let mut badDep := 0
  let mut nInternal := 0
  for n in natives do
    let axs ← liftCoreM (collectAxioms n)
    let ok := axs.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
    if !ok then badAx := badAx + 1; fail := true
    let mut ncDeps : Array Name := #[]
    unless n.isInternal do
      for d in (depClosure env n).toList do
        if let some m := moduleOf env d then
          if isNCModule m then ncDeps := ncDeps.push d
    if n.isInternal then nInternal := nInternal + 1
    if ncDeps.size > 0 then badDep := badDep + 1; fail := true
    IO.println s!"{n} | axioms {axs.toList} | {if ok && ncDeps.size == 0 then "ok" else "FAIL"}{if n.isInternal then " (internal)" else ""}{if ncDeps.size > 0 then s!" | NC deps: {ncDeps.toList}" else ""}"
  IO.println s!"audit: {natives.size} constants declared in QITFoundation.Native.* modules ({nInternal} internal); axiom violations: {badAx}; constants reaching AxQM.NC.*: {badDep}"
  if fail then throwError "native NC audit FAILED" else IO.println "audit: OK"
