# Open statements (bounty candidates)

On this branch foundation-ax has **no open statement**: `openStatements` in `scripts/AxiomAudit.lean`
is empty and the audit fails on any `sorry`, `native_decide` or project-local `axiom`.

v0.2.0 had exactly one open statement, the HSW direct part `Native.channelHolevo_le_classicalCapacity`
(`channelHolevo E ≤ classicalCapacity E hE`, Wilde Thm 20.3.1, `≥` direction). It is now proved, with the
statement unchanged, in `QITFoundation/R50/Native/Coding/HSWDirect.lean`, from AxQMLib's product-state HSW
theorem (`AxQM.channelHolevoChi_le_productStateCapacity`, Nielsen & Chuang Thm 12.8) via two bridges:
foundation-ax's `channelHolevo` is AxQMLib's `channelHolevoChi`, and every product-state code is an
unrestricted code. It was a candidate for a bounty on research.nonlocally.org; no bounty was posted.
