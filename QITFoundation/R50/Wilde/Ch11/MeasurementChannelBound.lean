import ToMathlib.Analysis.InnerProductSpace.CFCTensor
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Wilde.Ch11.RelativeEntropyLog
import QITFoundation.R50.Wilde.Core.MeasurementKraus
import QITFoundation.R50.Wilde.Core.PartialTraceCyclic

/-! The operator inequality and measurement-channel bound of Wilde, Theorem 11.9.5.
Port of the Apache-2.0 formalization of Wilde's text by the same author. -/

open ContinuousLinearMap InnerProductSpace
open scoped TensorProduct InnerProductSpace

/-- Compatibility of the linear and continuous adjoints. -/
theorem LinearMap.adjoint_coe_clm' {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (M : E →L[ℂ] F) :
    LinearMap.adjoint (M : E →ₗ[ℂ] F) = (ContinuousLinearMap.adjoint M : F →ₗ[ℂ] E) := by
  exact ContinuousLinearMap.adjoint_toLinearMap M

namespace Wilde.Ch11

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Conjugation is monotone for the Loewner order. -/
theorem conj_le_conj {X Y : E →L[ℂ] E} (h : X ≤ Y) (S : E →L[ℂ] E) :
    S ∘L X ∘L adjoint S ≤ S ∘L Y ∘L adjoint S := by
  rw [ContinuousLinearMap.le_def] at h ⊢
  have := h.conj_adjoint S
  rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub] at this

omit [FiniteDimensional ℂ E] in
/-- Scalar identities are monotone in their real scalar. -/
theorem algebraMap_le_algebraMap {b c : ℝ} (h : b ≤ c) :
    algebraMap ℂ (E →L[ℂ] E) (b : ℂ) ≤ algebraMap ℂ (E →L[ℂ] E) (c : ℂ) := by
  rw [ContinuousLinearMap.le_def, ← map_sub, ← Complex.ofReal_sub, Algebra.algebraMap_eq_smul_one]
  exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (by exact_mod_cast sub_nonneg.mpr h)

/-- The per-outcome operator bound from the squared norm bounds. -/
theorem sum_sq_conj_sq_le {κ : Type*} [Fintype κ] (S : κ → E →L[ℂ] E) (T : E →L[ℂ] E)
    (hS : ∀ k, IsSelfAdjoint (S k)) (hT : IsSelfAdjoint T) (hΓ : ∑ k, S k ∘L S k = 1) {c : ℝ}
    (hc : ∀ k, ‖T ∘L S k‖ ^ 2 ≤ c) :
    ∑ k, (S k ∘L S k) ∘L (T ∘L T) ∘L (S k ∘L S k) ≤ algebraMap ℂ (E →L[ℂ] E) (c : ℂ) := by
  have hk : ∀ k, (S k ∘L S k) ∘L (T ∘L T) ∘L (S k ∘L S k)
      ≤ S k ∘L algebraMap ℂ (E →L[ℂ] E) (c : ℂ) ∘L S k := by
    intro k
    have h1 := adjoint_comp_self_le_algebraMap_opNorm_sq (T ∘L S k)
    rw [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint (S k), (hS k).star_eq,
      ← ContinuousLinearMap.star_eq_adjoint T, hT.star_eq] at h1
    have h3 := conj_le_conj (h1.trans (algebraMap_le_algebraMap (hc k))) (S k)
    rw [← ContinuousLinearMap.star_eq_adjoint (S k), (hS k).star_eq] at h3
    have heq : (S k ∘L S k) ∘L (T ∘L T) ∘L (S k ∘L S k)
        = S k ∘L ((S k ∘L T) ∘L (T ∘L S k)) ∘L S k := by
      simp only [ContinuousLinearMap.comp_assoc]
    rw [heq]
    exact h3
  have hk' : ∀ k, S k ∘L algebraMap ℂ (E →L[ℂ] E) (c : ℂ) ∘L S k = (c : ℂ) • (S k ∘L S k) := by
    intro k
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [ContinuousLinearMap.le_def]
  have hsum : algebraMap ℂ (E →L[ℂ] E) (c : ℂ) - ∑ k, (S k ∘L S k) ∘L (T ∘L T) ∘L (S k ∘L S k)
      = ∑ k, ((c : ℂ) • (S k ∘L S k) - (S k ∘L S k) ∘L (T ∘L T) ∘L (S k ∘L S k)) := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hΓ, Algebra.algebraMap_eq_smul_one]
  rw [hsum]
  refine ContinuousLinearMap.isPositive_sum _ fun k _ ↦ ?_
  have := (ContinuousLinearMap.le_def).mp (hk k)
  rwa [hk'] at this

variable {Z F : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- The measurement-channel bound of Theorem 11.9.5, step (v). -/
theorem measKraus_conj_sum_le (e : OrthonormalBasis ι ℂ Z) (a : OrthonormalBasis κ ℂ E)
    (T : ι → E →L[ℂ] E) (S : ν → E →L[ℂ] E)
    (hS : ∀ k, IsSelfAdjoint (S k)) (hT : ∀ x, IsSelfAdjoint (T x)) (hΓ : ∑ k, S k ∘L S k = 1)
    {c : ℝ} (hc : ∀ x k, ‖T x ∘L S k‖ ^ 2 ≤ c)
    (ρ : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) (hρ : ρ.IsPositive) :
    krausSumₗ (Wilde.Core.measKraus (F := F) e a T)
        (∑ k, TensorProduct.mapL (S k ∘L S k) (1 : F →L[ℂ] F) ∘L ρ
          ∘L TensorProduct.mapL (S k ∘L S k) (1 : F →L[ℂ] F))
      ≤ (c : ℂ) • TensorProduct.mapL (1 : Z →L[ℂ] Z)
          (LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft a
            (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))) := by
  rw [Wilde.Core.krausSumₗ_measKraus]
  have hinner : ∀ x, ((TensorProduct.mapL (T x) (1 : F →L[ℂ] F)
        ∘L (∑ k, TensorProduct.mapL (S k ∘L S k) (1 : F →L[ℂ] F) ∘L ρ
          ∘L TensorProduct.mapL (S k ∘L S k) (1 : F →L[ℂ] F))
        ∘L adjoint (TensorProduct.mapL (T x) (1 : F →L[ℂ] F)) : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F)
        : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)
      = ∑ k, TensorProduct.map ((T x ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E) LinearMap.id
          ∘ₗ (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)
          ∘ₗ TensorProduct.map (LinearMap.adjoint ((T x ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E))
              LinearMap.id := by
    intro x
    rw [TensorProduct.mapL_adjoint, ← ContinuousLinearMap.star_eq_adjoint (1 : F →L[ℂ] F), star_one,
      ← ContinuousLinearMap.star_eq_adjoint (T x), (hT x).star_eq]
    have hk : ∀ k, TensorProduct.map (LinearMap.adjoint ((T x ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E))
        (LinearMap.id : F →ₗ[ℂ] F)
        = TensorProduct.map ((S k ∘L S k : E →L[ℂ] E) : E →ₗ[ℂ] E) LinearMap.id
          ∘ₗ TensorProduct.map ((T x : E →L[ℂ] E) : E →ₗ[ℂ] E) LinearMap.id := by
      intro k
      rw [LinearMap.adjoint_coe_clm', ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.star_eq_adjoint (S k), (hS k).star_eq,
        ← ContinuousLinearMap.star_eq_adjoint (T x), (hT x).star_eq,
        ContinuousLinearMap.toLinearMap_comp, ← TensorProduct.map_comp, LinearMap.id_comp]
    have hk' : ∀ k, TensorProduct.map ((T x ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E)
        (LinearMap.id : F →ₗ[ℂ] F)
        = TensorProduct.map ((T x : E →L[ℂ] E) : E →ₗ[ℂ] E) LinearMap.id
          ∘ₗ TensorProduct.map ((S k ∘L S k : E →L[ℂ] E) : E →ₗ[ℂ] E) LinearMap.id := by
      intro k
      rw [ContinuousLinearMap.toLinearMap_comp, ← TensorProduct.map_comp, LinearMap.id_comp]
    simp_rw [hk, hk']
    refine LinearMap.ext fun w ↦ ?_
    simp only [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_sum, LinearMap.comp_apply,
      LinearMap.sum_apply, map_sum, TensorProduct.mapL_toLinearMap, ContinuousLinearMap.one_def,
      ContinuousLinearMap.coe_id]
  have hpos : ∀ x, (((c : ℝ) : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)
      - ∑ k, LinearMap.adjoint ((T x ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E)
          ∘ₗ ((T x ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E)).IsPositive := by
    intro x
    have h := (ContinuousLinearMap.le_def).mp (sum_sq_conj_sq_le S (T x) hS (hT x) hΓ (hc x))
    have hterm : ∀ k, LinearMap.adjoint ((T x ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E)
        ∘ₗ ((T x ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E)
        = (((S k ∘L S k) ∘L (T x ∘L T x) ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
      intro k
      rw [LinearMap.adjoint_coe_clm', ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.star_eq_adjoint (S k), (hS k).star_eq,
        ← ContinuousLinearMap.star_eq_adjoint (T x), (hT x).star_eq, ← ContinuousLinearMap.toLinearMap_comp]
      congr 1
    simp_rw [hterm]
    have hcoe : (((c : ℝ) : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)
        - ∑ k, (((S k ∘L S k) ∘L (T x ∘L T x) ∘L (S k ∘L S k) : E →L[ℂ] E) : E →ₗ[ℂ] E))
        = ((algebraMap ℂ (E →L[ℂ] E) (c : ℂ) - ∑ k, (S k ∘L S k) ∘L (T x ∘L T x) ∘L (S k ∘L S k)
            : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
      rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sum, Algebra.algebraMap_eq_smul_one,
        ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id]
    rw [hcoe]
    exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr h
  have hx : ∀ x, (0 : F →L[ℂ] F) ≤ (c : ℂ) • LinearMap.toContinuousLinearMap
        (LinearMap.partialTraceLeft a (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))
      - LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft a
        ((TensorProduct.mapL (T x) (1 : F →L[ℂ] F)
          ∘L (∑ k, TensorProduct.mapL (S k ∘L S k) (1 : F →L[ℂ] F) ∘L ρ
            ∘L TensorProduct.mapL (S k ∘L S k) (1 : F →L[ℂ] F))
          ∘L adjoint (TensorProduct.mapL (T x) (1 : F →L[ℂ] F)) : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F)
          : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)) := by
    intro x
    rw [hinner, ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.isPositive_toLinearMap_iff,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul, LinearMap.coe_toContinuousLinearMap,
      LinearMap.coe_toContinuousLinearMap]
    simp_rw [← LinearMap.partialTraceLeftLM_apply]
    rw [map_sum]
    simp_rw [LinearMap.partialTraceLeftLM_apply]
    exact LinearMap.partialTraceLeft_sum_conj_le a _ (hpos x) hρ.toLinearMap
  rw [ContinuousLinearMap.le_def]
  have hone : ∀ X : F →L[ℂ] F, TensorProduct.mapL (1 : Z →L[ℂ] Z) X
      = ∑ x, TensorProduct.mapL (rankOne ℂ (e x) (e x)) X := by
    intro X
    rw [ContinuousLinearMap.one_def, ← e.sum_rankOne_eq_id, TensorProduct.mapL_sum_left]
  rw [← TensorProduct.mapL_smul_right, hone, ← Finset.sum_sub_distrib]
  refine ContinuousLinearMap.isPositive_sum _ fun x _ ↦ ?_
  rw [← TensorProduct.mapL_sub_right, ← ContinuousLinearMap.nonneg_iff_isPositive]
  have hR : (0 : Z →L[ℂ] Z) ≤ rankOne ℂ (e x) (e x) :=
    (ContinuousLinearMap.nonneg_iff_isPositive).mpr
      (ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mpr ⟨1, fun _ => e x, by simp⟩)
  exact TensorProduct.mapL_nonneg hR (hx x)

end Wilde.Ch11
