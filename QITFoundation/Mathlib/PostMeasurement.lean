/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.PostMeasurement

/-!
# Post-measurement operators

For measurement operators `M i` and a density operator `ρ`, outcome `i` occurs with probability
`p(i) = Tr{(M i)† (M i) ρ}` and leaves the system in

  `ρᵢ = M i ρ (M i)† / p(i)`

(Wilde, eqs. (4.93)–(4.94); Nielsen & Chuang §2.4.1, the density-operator form of Postulate 3).

## Main definitions

* `ContinuousLinearMap.postOp M ρ i = M i ρ (M i)†` (unnormalised).
* `ContinuousLinearMap.postState M ρ i = (Tr{(M i)† (M i) ρ})⁻¹ • postOp M ρ i`.

`postState` is total, as its restated header takes no hypothesis. When the outcome has probability
zero the inverse is `0` (Mathlib's convention `0⁻¹ = 0`) and `postState` is `0`, which is not a
state. Every state-level use (`AxQM.Measurement.postMeasurement`) requires the outcome
probability to be nonzero; see AxQMLib's `ContinuousLinearMap.postState_isDensityOp`.
-/

open scoped InnerProductSpace ComplexOrder

namespace ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem IsPositive.postOp {ρ : E →L[ℂ] E} (hρ : ρ.IsPositive) (M : ι → (E →L[ℂ] E)) (i : ι) :
    (postOp M ρ i).IsPositive :=
  hρ.conj_adjoint (M i)

end ContinuousLinearMap
