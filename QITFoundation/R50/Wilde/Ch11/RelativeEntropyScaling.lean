import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.GeneralizedRelativeEntropy
import QITFoundation.R50.Wilde.Ch11.Exercise11_8_6
import QITFoundation.R50.Wilde.Ch11.Theorem11_8_1

/-!
# Support-aware scaling of the second relative entropy argument

Ported from the Wilde formalization (Apache-2.0). Transport the Euclidean scaling identity
through the standard orthonormal coordinates. This is the finite support branch
of Wilde Exercise 11.8.9, with the first scaling factor equal to one.
-/

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace Wilde.Ch11

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The coordinate unitary of the standard orthonormal basis, as a continuous linear map. -/
noncomputable def coordIsometry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) :=
  ((stdOrthonormalBasis ℂ E).repr.toContinuousLinearEquiv : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))

theorem adjoint_coordIsometry_comp_self :
    adjoint (coordIsometry E) ∘L coordIsometry E = 1 := by
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    one_apply_eq_self]
  exact (stdOrthonormalBasis ℂ E).repr.inner_map_map y x

/-- Scaling the second argument on the finite support branch (Wilde Exercise 11.8.9). -/
theorem quantumRelativeEntropy_smul_right_of_hasSupportLE [IsScalarTower ℝ ℂ (E →L[ℂ] E)]
    {ρ σ : E →L[ℂ] E} (hρ : ρ.IsPositive) (hσ : σ.IsPositive) (hρσ : HasSupportLE ρ σ)
    {d : ℝ} (hd : 0 < d) :
    quantumRelativeEntropy ρ (d • σ)
      = quantumRelativeEntropy ρ σ
        - RCLike.re (LinearMap.trace ℂ E (ρ : E →ₗ[ℂ] E)) * Real.log d := by
  have : IsScalarTower ℝ ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℂ E))) :=
    ⟨fun r c x => by
      show ((r : ℂ) * c) • x = (r : ℂ) • c • x
      exact mul_smul (r : ℂ) c x⟩
  set U := coordIsometry E
  have hU : adjoint U ∘L U = 1 := adjoint_coordIsometry_comp_self
  have hρ' : (U ∘L ρ ∘L adjoint U).IsPositive := hρ.conj_adjoint U
  have hσ' : (U ∘L σ ∘L adjoint U).IsPositive := hσ.conj_adjoint U
  have hsupp' := Wilde.Ch11.hasSupportLE_conj_isometry hU hρσ
  have hdσ : (d • σ).IsPositive := by
    rw [← Complex.coe_smul]
    exact hσ.smul_of_nonneg (by exact_mod_cast hd.le)
  have h1 := Wilde.Ch11.quantumRelativeEntropy_conj_isometry' hU hρ.isSelfAdjoint hdσ.isSelfAdjoint
  have h2 := Wilde.Ch11.quantumRelativeEntropy_conj_isometry' hU hρ.isSelfAdjoint hσ.isSelfAdjoint
  have h3 := quantumRelativeEntropy_smul_smul_of_hasSupportLE hρ' hσ' hsupp' one_pos hd
  have hsm : U ∘L (d • σ) ∘L adjoint U = d • (U ∘L σ ∘L adjoint U) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul]
  have htr : RCLike.re (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))
      ((U ∘L ρ ∘L adjoint U : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ]
          EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))
        : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E))))
      = RCLike.re (LinearMap.trace ℂ E (ρ : E →ₗ[ℂ] E)) := by
    congr 1
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
      LinearMap.comp_assoc, ← ContinuousLinearMap.toLinearMap_comp, hU, ContinuousLinearMap.one_def,
      ContinuousLinearMap.coe_id, LinearMap.comp_id]
  rw [← h1, hsm, ← one_smul ℝ (U ∘L ρ ∘L adjoint U), h3, one_mul, one_mul, htr, h2,
    one_div, Real.log_inv]
  ring

/-- The scaling identity with the real scalar coerced to complex. -/
theorem quantumRelativeEntropy_ofReal_smul_right_of_hasSupportLE [IsScalarTower ℝ ℂ (E →L[ℂ] E)]
    {ρ σ : E →L[ℂ] E} (hρ : ρ.IsPositive) (hσ : σ.IsPositive) (hρσ : HasSupportLE ρ σ)
    {d : ℝ} (hd : 0 < d) :
    quantumRelativeEntropy ρ ((d : ℂ) • σ)
      = quantumRelativeEntropy ρ σ
        - RCLike.re (LinearMap.trace ℂ E (ρ : E →ₗ[ℂ] E)) * Real.log d := by
  rw [Complex.coe_smul]
  exact quantumRelativeEntropy_smul_right_of_hasSupportLE hρ hσ hρσ hd

/-- Real scalars act on complex continuous linear maps through complex scalars. -/
theorem isScalarTower_real_complex_clm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsScalarTower ℝ ℂ (E →L[ℂ] E) :=
  ⟨fun r c x => by
    show ((r : ℂ) * c) • x = (r : ℂ) • c • x
    exact mul_smul (r : ℂ) c x⟩

end Wilde.Ch11
