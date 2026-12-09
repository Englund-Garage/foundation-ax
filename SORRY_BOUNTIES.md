# Open statements (bounty candidates)

foundation-ax currently has **no open statements**: `openStatements` in `scripts/AxiomAudit.lean`
is empty (`[]`), and the axiom audit fails on any `sorry`, `native_decide`, or project-local
`axiom`.

v0.2.0 had exactly one open statement:

- `Native.channelHolevo_le_classicalCapacity` (`QITFoundation/R50/Native/Coding/ClassicalCapacity.lean`) —
  HSW direct part (`channelHolevo E ≤ classicalCapacity E hE`, Wilde Thm 20.3.1, `≥` direction).
  It is now proved **in-place** in `QITFoundation/R50/Native/Coding/ClassicalCapacity.lean`, with the
  statement unchanged, by bridging `AxQM.isProductStateAvgAchievableRate_of_lt_channelHolevoChi`
  (Nielsen & Chuang Thm 12.8) and `AxQM.Measurement.sum_bornProb_self_le_finrank` directly to
  `Native.IsClassicalAchievableRate`. It was a candidate for a bounty on research.nonlocally.org;
  no bounty was posted.

The Fock layer (`QITFoundation/R50/Native/Fock/Basic.lean`), listed as open in v0.1.0, has no
`sorry` in v0.2.0: its statements are proved.
