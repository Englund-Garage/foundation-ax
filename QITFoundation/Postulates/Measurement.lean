/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.POVM
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.Mathlib.PostMeasurement
import AxQM.Postulates.Measurement

/-!
# Measurement (Postulate 3), with outcome collapse

A quantum measurement is a finite family of measurement operators `M i` with the completeness
relation `∑ᵢ (M i)† (M i) = I`. On the state `ρ`, outcome `i` occurs with probability
`p(i) = Tr{(M i)† (M i) ρ}` (the Born rule) and the state becomes `M i ρ (M i)† / p(i)`
(Nielsen & Chuang §2.2.3, Postulate 3, and §2.4.1 for density operators; Wilde §4.2,
eqs. (4.90), (4.93), (4.94)).

## Main definitions

* `AxQM.Measurement ι S`: measurement operators indexed by the finite outcome type `ι`.
* `Measurement.bornProb m ρ i = re Tr{(M i)† (M i) ρ}`.
* `Measurement.postMeasurement m ρ i hp`: the post-measurement state, for `p(i) ≠ 0`.
* `Measurement.ofOrthonormalBasis b`: the projective measurement `M i = |b i⟩⟨b i|`.
* `Measurement.toPOVM m`: the POVM `{(M i)† (M i)}`.
-/

open ContinuousLinearMap InnerProductSpace


/-! ## Born-rule API

Variables are ordered `S`, `T`, then `ι`. -/

namespace AxQM

variable {S T : QSystem} {ι : Type*} [Fintype ι]

namespace Measurement

end Measurement

end AxQM
