import QITFoundation
import Lean.Util.CollectAxioms

/-!
# Axiom audit

Every declaration defined in a `QITFoundation.*` module may depend only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with one documented exception:

* `sorryAx` may occur **directly** only in the open statements listed in `openStatements`
  below (and in `SORRY_BOUNTIES.md`). Declarations that use one of those open statements inherit
  `sorryAx`; they are counted and listed, but any *other* direct use of `sorry` fails the audit.

`Lean.ofReduceBool` (`native_decide`), `Lean.trustCompiler` and any project-local `axiom` always
fail the audit. Postulates of quantum mechanics are not Lean axioms: they are the structures of
AxQMLib (`AxQM.QSystem`, `AxQM.State`, `AxQM.Evolution`, `AxQM.Measurement`, ...).

Run with `lake env lean scripts/AxiomAudit.lean`.
-/

section TensorGrouping
open AxQM
/-! `⊗` on systems and states is `infixr:70`: `A ⊗ B ⊗ C` parses as `A ⊗ (B ⊗ C)`. -/
example (A B C : QSystem) : (A ⊗ B ⊗ C) = (A ⊗ (B ⊗ C)) := rfl
example (A B C : QSystem) (ρ : State A) (σ : State B) (τ : State C) :
    (ρ ⊗ σ ⊗ τ : State (A ⊗ B ⊗ C)) = (ρ ⊗ (σ ⊗ τ) : State (A ⊗ (B ⊗ C))) := rfl
end TensorGrouping

/-- The open statements (see `SORRY_BOUNTIES.md`): the only declarations allowed to contain `sorry`. -/
def openStatements : List Lean.Name :=
  [`Native.channelHolevo_le_classicalCapacity]

open Lean Meta in
/-- The nearest non-internal ancestor of an auxiliary declaration name. -/
partial def publicParent (n : Name) : Name :=
  if n.isInternal then
    match n with
    | .str p _ => publicParent p
    | .num p _ => publicParent p
    | .anonymous => n
  else n

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut directSorry : Array Name := #[]
  let mut inherited : Array Name := #[]
  -- direct `sorryAx` occurrences, attributed to their public declaration
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`QITFoundation).isPrefixOf m do continue
    if ci.getUsedConstantsAsSet.contains ``sorryAx then
      let p := publicParent n
      unless directSorry.contains p do directSorry := directSorry.push p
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
    let extra := axs.filter (fun a => !allowed.contains a && a != ``sorryAx)
    unless extra.isEmpty do bad := bad.push (n, extra)
    if axs.contains ``sorryAx && !openStatements.contains n then inherited := inherited.push n
  for n in directSorry do
    unless openStatements.contains n do bad := bad.push (n, #[``sorryAx])
  for n in openStatements do
    unless env.contains n do throwError s!"axiom audit: listed open statement {n} not found"
  IO.println s!"axiom audit: {checked} declarations checked"
  IO.println s!"axiom audit: {openStatements.length} listed open statements (sorryAx allowed): {openStatements}"
  IO.println s!"axiom audit: {directSorry.size} declarations contain sorry directly: {directSorry}"
  IO.println s!"axiom audit: {inherited.size} declarations inherit sorryAx from a listed open statement"
  for n in inherited.qsort (·.toString < ·.toString) do IO.println s!"  inherits sorryAx: {n}"
  if bad.isEmpty then
    IO.println s!"axiom audit: OK, {checked - inherited.size - openStatements.length} declarations use only propext/Classical.choice/Quot.sound"
  else
    for (n, a) in bad do IO.eprintln s!"axiom audit: {n} uses {a}"
    throwError s!"axiom audit FAILED: {bad.size} declarations"
