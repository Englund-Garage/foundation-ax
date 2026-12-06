# Open statements (bounty candidates)

foundation-ax v0.2.0 has exactly one open statement. It is the only declaration allowed to
contain `sorry`, and it is listed by name in `openStatements` in `scripts/AxiomAudit.lean`. The
audit fails on a `sorry` anywhere else. Declarations that use the open statement inherit
`sorryAx`; the audit prints them.

The statement is a candidate for a bounty on research.nonlocally.org. No bounty has been posted,
and no budget has been set.

| # | File | Declaration | Statement | Suggested difficulty |
|---|---|---|---|---|
| 1 | `QITFoundation/R50/Native/Coding/ClassicalCapacity.lean` | `Native.channelHolevo_le_classicalCapacity` | HSW direct part: for a channel `E` on `State S`, the one-shot Holevo information is an achievable rate, `channelHolevo E ≤ classicalCapacity E hE` (Wilde Thm 20.3.1, `≥` direction). | Hard (random coding + packing lemma); large bounty |

The Fock layer (`QITFoundation/R50/Native/Fock/Basic.lean`), listed as open in v0.1.0, has no
`sorry` in v0.2.0: its statements are proved.

Rules for a bounty, when posted: the solver replaces the `sorry` with a proof; the file must build
against the pinned AxQMLib/Mathlib, the statement must be unchanged, and the axiom audit must
pass with `openStatements` empty (no `sorryAx`, no `Lean.ofReduceBool`, no new `axiom`).
