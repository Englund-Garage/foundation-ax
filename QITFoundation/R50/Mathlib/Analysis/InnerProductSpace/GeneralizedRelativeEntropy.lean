import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful
import ToMathlib.Analysis.InnerProductSpace.GeneralizedRelativeEntropy

open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap

variable {ι : Type*} [Fintype ι]

namespace R50Aux

/-- Scaling a logarithmic trace on the finite support branch. -/
theorem re_trace_log_smul_supported
    {A B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hB : IsSelfAdjoint B) (h : A.HasSupportLE B) {c d : ℝ}
    (hd : 0 < d) :
    RCLike.re (LinearMap.trace ℂ (EuclideanSpace ℂ ι)
      ((cfc Real.log (d • B)).toLinearMap ∘ₗ (c • A).toLinearMap)) =
    c * RCLike.re (LinearMap.trace ℂ (EuclideanSpace ℂ ι)
      ((cfc Real.log B).toLinearMap ∘ₗ A.toLinearMap)) +
    c * RCLike.re (LinearMap.trace ℂ (EuclideanSpace ℂ ι) A.toLinearMap) * Real.log d := by
  obtain ⟨b, μ, hb⟩ := exists_eigenbasis hB
  have hs (i) : (d • B) (b i) = ((d * μ i : ℝ) : ℂ) • b i := by
    simp only [smul_apply, hb, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul, Complex.ofReal_mul]
    rfl
  rw [re_trace_cfc_comp b hs, re_trace_cfc_comp b hb,
    LinearMap.trace_eq_sum_inner _ b, map_sum]
  simp only [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    RCLike.re_ofReal_mul, coe_coe]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : μ i = 0
  · have hz : B (b i) = 0 := by simp [hb, hi]
    have ha : A (b i) = 0 := h hz
    simp [hi, ha]
  · rw [Real.log_mul (ne_of_gt hd) hi]
    ring

end R50Aux

end ContinuousLinearMap
