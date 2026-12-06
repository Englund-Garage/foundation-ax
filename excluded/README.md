# Excluded from v0.2.0

These Lean files are part of the Wilde and Native layers but are **not** built in v0.2.0: they
were ported to AxQMLib / Lean v4.36.0 / current Mathlib but still hit proof-search timeouts or
tactic drift that was not resolved for this release. They are not imported by `QITFoundation.lean`
and are not part of the `QITFoundation` library, the axiom audit or CI. Each depends on nothing that
is excluded except as listed below. They are kept here for the next release.

**Wilde (dephasing channel)**
- `R50/Wilde/Ch13/Exercise13_4_2_Dephasing.lean` (timeout in `dephasingChannelBook_eq_mix`)
- dependents: `R50/Wilde/Ch13/Exercise13_4_2.lean`, `R50/Wilde/Applications/DephasingConverse.lean`,
  `R50/Wilde/Ch21/Exercise21_6_2Achievable.lean`, `R50/Wilde/Ch24/Exercise24_7_1CoherentInfo.lean`

**Native Fock (entropy photon-number inequality ladder)**
- `R50/Native/Fock/PhotonEntropy.lean` and `R50/Native/Fock/Contraction.lean` (timeouts)
- dependents: `Bridge/PhotonEntropy`, `Duality`, `EPnI`, `FiniteVariation`, `GibbsVariational`,
  `Minimum`, `PhotonInequality`, `PhysicalMinimum`, `ThermalLimit` (all under `R50/Native/Fock/`)

In particular the entropy photon-number inequality (`EPnI`) itself is not in v0.2.0; the Fock
layers below it (number basis, entropy, thermal states, beam splitter, generator, Herglotz,
Gibbs) are.
