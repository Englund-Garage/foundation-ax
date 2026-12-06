-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.Mathlib.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperatorOps

/-!
# Support of a positive operator lies inside the support of `1 ⊗ (its marginal)`

`ker (1_Z ⊗ Tr_Z ω) ≤ ker ω` for `ω ≥ 0` on `Z ⊗ R`: the `HasSupportLE` hypothesis that every
`D(ω ‖ 1 ⊗ ω_R)` step of chapter 11 needs when `ω_R` is singular (Exercise 11.8.3's strictly-positive
branch is the case this dissolves). Proof: decompose `u = ∑ᵢ bᵢ ⊗ uᵢ`; `(1 ⊗ T) u = 0` kills each
`T uᵢ`; `⟪uᵢ, T uᵢ⟫ = 0` forces `re ⟪bₖ ⊗ uᵢ, ω (bₖ ⊗ uᵢ)⟫ = 0` for every `k`
(`IsPositive.re_inner_tmul_eq_zero_of_inner_partialTraceLeft_eq_zero`), so each block is in `ker ω`.
Ported from the Wilde formalization (Apache-2.0); Wilde, *Quantum Information Theory*, Def. 11.8.1 and §11.8.
-/

open scoped TensorProduct InnerProductSpace
open ContinuousLinearMap

namespace Wilde.Core

variable {Z R : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
  {ι : Type*} [Fintype ι]

/-- **Support of the marginal**: `ker (1 ⊗ Tr_Z ω) ≤ ker ω` for positive `ω` on `Z ⊗ R`. -/
theorem hasSupportLE_mapL_one_partialTraceLeft [DecidableEq ι] (b : OrthonormalBasis ι ℂ Z)
    {ω : Z ⊗[ℂ] R →L[ℂ] Z ⊗[ℂ] R} (hω : ω.IsPositive) :
    HasSupportLE ω (TensorProduct.mapL (1 : Z →L[ℂ] Z)
      (LinearMap.toContinuousLinearMap
        (LinearMap.partialTraceLeft b (ω : Z ⊗[ℂ] R →ₗ[ℂ] Z ⊗[ℂ] R)))) := by
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu ⊢
  set T := LinearMap.partialTraceLeft b (ω : Z ⊗[ℂ] R →ₗ[ℂ] Z ⊗[ℂ] R) with hT
  -- decompose `u = ∑ i, b i ⊗ u i`
  have hdecomp : u = ∑ i, b i ⊗ₜ[ℂ] LinearMap.restrictLeft b i u := by
    have := LinearMap.congr_fun (LinearMap.sum_embedLeft_comp_restrictLeft (F := R) b) u
    simpa [LinearMap.sum_apply, LinearMap.embedLeft] using this.symm
  -- each block is killed by `T`: `restrictLeft` intertwines `1 ⊗ T` with `T`
  have hTi : ∀ i, T (LinearMap.restrictLeft b i u) = 0 := by
    intro i
    have h1 := LinearMap.congr_fun (LinearMap.restrictLeft_comp_tensorMap_id (F := R) b T i) u
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    rw [← h1]
    simpa [TensorProduct.mapL_apply, ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id]
      using congrArg (LinearMap.restrictLeft (F := R) b i) hu
  -- hence each `ω (b k ⊗ u i) = 0`
  have hblock : ∀ k i, ω (b k ⊗ₜ[ℂ] LinearMap.restrictLeft b i u) = 0 := by
    intro k i
    have hy : ⟪LinearMap.restrictLeft b i u, T (LinearMap.restrictLeft b i u)⟫_ℂ = 0 := by
      rw [hTi, inner_zero_right]
    have := LinearMap.IsPositive.re_inner_tmul_eq_zero_of_inner_partialTraceLeft_eq_zero b
      hω.toLinearMap hy k
    exact apply_eq_zero_of_re_inner_self_eq_zero (ContinuousLinearMap.nonneg_iff_isPositive.mpr hω)
      this
  rw [hdecomp, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hblock i i

end Wilde.Core

namespace AxQM

/-- **State form**: every state on `S ⊗ T` is supported inside `1_S ⊗ ρ_T`. Stated generically in the
systems so that the carrier unfolds by `rfl`. -/
theorem State.hasSupportLE_mapL_one_reducedRight {S T : QSystem} (ρ : State (QSystem.compose S T)) :
    HasSupportLE ρ.op (TensorProduct.mapL (1 : S.space →L[ℂ] S.space) ρ.reducedRight.op) := by
  rw [State.reducedRight_op]
  exact Wilde.Core.hasSupportLE_mapL_one_partialTraceLeft _ ρ.isDensity.isPositive

end AxQM
