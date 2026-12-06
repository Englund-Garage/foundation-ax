# Open statements (bounty candidates)

foundation-ax v0.1.0 has **no** `sorry`: every declaration in `QITFoundation.*` is proved, and the
axiom audit (`scripts/AxiomAudit.lean`) allows only `propext`, `Classical.choice` and `Quot.sound`.

The statements below are open in the layers being ported for v0.2.0. They stay in place, marked
with `sorry`, in their own files; they are candidates for bounties on research.nonlocally.org.
No bounty has been posted, and no budget has been set.

| # | File (v0.2.0 layer) | Declaration | Statement | Suggested difficulty |
|---|---|---|---|---|
| 1 | `QITFoundation/R50/Native/Coding/ClassicalCapacity.lean` | `channelHolevo_le_classicalCapacity` | HSW direct part: for a channel `E` on `State S`, the one-shot Holevo information is an achievable rate, `channelHolevo E ≤ classicalCapacity E hE` (Wilde Thm 20.3.1, `≥` direction). | Hard (random coding + packing lemma); large bounty |
| 2 | `QITFoundation/R50/Native/Fock/Basic.lean` | (see file; phase-1 statement sketch) | Native infinite-dimensional bosonic layer: one remaining `sorry` in the Fock-space statement sketch. | To be scoped when the Fock layer is ported |

Rules for a bounty, when posted: the solver replaces the `sorry` with a proof; the file must build
against the pinned AxQMLib/Mathlib, the statement must be unchanged, and the axiom audit must
pass (no `sorryAx`, no `Lean.ofReduceBool`, no new `axiom`).
