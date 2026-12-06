import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.QuantumRelativeEntropy
import QITFoundation.Mathlib.CFCSpectral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful

open scoped Topology InnerProductSpace ComplexOrder
open Filter

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]

namespace R50Aux

/-- Compute a logarithmic cross term in the eigenbasis of its functional-calculus argument. -/
theorem re_trace_cfc_comp {ι : Type*} [Fintype ι] {A B : E →L[ℂ] E}
    (b : OrthonormalBasis ι ℂ E) {μ : ι → ℝ}
    (hb : ∀ i, B (b i) = (μ i : ℂ) • b i) (f : ℝ → ℝ) :
    RCLike.re (LinearMap.trace ℂ E ((cfc f B).toLinearMap ∘ₗ A.toLinearMap)) =
      ∑ i, f (μ i) * RCLike.re ⟪b i, A (b i)⟫_ℂ := by
  have hB := isSelfAdjoint_of_eigenbasis b hb
  have hf : IsSelfAdjoint (cfc f B) := isSelfAdjoint_of_eigenbasis b
    (fun i => hB.cfc_apply_of_apply_eq_smul f (hb i))
  rw [LinearMap.trace_eq_sum_inner _ b, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change RCLike.re ⟪b i, cfc f B (A (b i))⟫_ℂ = _
  have hsym := (isSelfAdjoint_iff_isSymmetric.mp hf) (b i) (A (b i))
  change ⟪cfc f B (b i), A (b i)⟫_ℂ = ⟪b i, cfc f B (A (b i))⟫_ℂ at hsym
  rw [← hsym, hB.cfc_apply_of_apply_eq_smul f (hb i), inner_smul_left]
  simp

/-- The kernel support condition removes precisely the singular logarithmic coefficients. -/
theorem tendsto_re_trace_log_shift {X Y : E →L[ℂ] E}
    (hY : IsSelfAdjoint Y) (h : X.HasSupportLE Y) :
    Tendsto (fun ε : ℝ => RCLike.re (LinearMap.trace ℂ E
      ((cfc Real.log (Y + (ε : ℂ) • 1)).toLinearMap ∘ₗ
        (X + (ε : ℂ) • 1).toLinearMap))) (𝓝[>] 0)
      (𝓝 (RCLike.re (LinearMap.trace ℂ E
        ((cfc Real.log Y).toLinearMap ∘ₗ X.toLinearMap)))) := by
  obtain ⟨b, μ, hb⟩ := exists_eigenbasis hY
  have hs (ε : ℝ) (i) : (Y + (ε : ℂ) • 1) (b i) = ((μ i + ε : ℝ) : ℂ) • b i := by
    simp [hb, add_smul]
  have ht (ε : ℝ) : RCLike.re (LinearMap.trace ℂ E
      ((cfc Real.log (Y + (ε : ℂ) • 1)).toLinearMap ∘ₗ
        (X + (ε : ℂ) • 1).toLinearMap)) =
      ∑ i, Real.log (μ i + ε) * (RCLike.re ⟪b i, X (b i)⟫_ℂ + ε) := by
    rw [re_trace_cfc_comp b (hs ε)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_right,
      inner_smul_right, b.inner_eq_ite, ite_true, mul_one, map_add, RCLike.re_to_complex,
      Complex.ofReal_re]
  simp_rw [ht]
  rw [re_trace_cfc_comp b hb]
  apply tendsto_finsetSum
  intro i _
  by_cases hi : μ i = 0
  · have hy : Y (b i) = 0 := by simp [hb, hi]
    have hx : X (b i) = 0 := h hy
    simpa [hi, hx, mul_comm] using
      (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hlim : Tendsto (fun ε : ℝ => μ i + ε) (𝓝[>] 0) (𝓝 (μ i)) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun ε : ℝ => μ i + ε) (𝓝[>] 0) (𝓝 (μ i + 0)))
    simpa only [add_zero, Function.comp_apply, id_eq] using ((Real.continuousAt_log hi).tendsto.comp hlim).mul
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))

end R50Aux

end ContinuousLinearMap
