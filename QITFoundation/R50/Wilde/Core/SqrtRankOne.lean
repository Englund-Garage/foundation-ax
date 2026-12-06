import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The square root of a rank-one operator

The square root of `|v⟩⟨v|` is `‖v‖⁻¹ • |v⟩⟨v|`, including at zero.
Proved using the nonnegative square-root characterisation `CFC.sqrt_eq_iff`.
Ported from the Apache-2.0 formalization of Wilde's text by the same author.
-/

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace Wilde.Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

set_option synthInstance.maxHeartbeats 100000 in
/-- `√(|v⟩⟨v|) = ‖v‖⁻¹ |v⟩⟨v|`, also at `v = 0`. -/
theorem cfc_real_sqrt_rankOne_self (v : E) :
    cfc Real.sqrt (rankOne ℂ v v) = ((‖v‖⁻¹ : ℝ) : ℂ) • rankOne ℂ v v := by
  have hR : (rankOne ℂ v v).IsPositive :=
    ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mpr ⟨1, fun _ => v, by simp⟩
  have hpos : 0 ≤ rankOne ℂ v v := (ContinuousLinearMap.nonneg_iff_isPositive).mpr hR
  have hpos' : 0 ≤ ((‖v‖⁻¹ : ℝ) : ℂ) • rankOne ℂ v v :=
    (ContinuousLinearMap.nonneg_iff_isPositive).mpr
      (hR.smul_of_nonneg (by exact_mod_cast inv_nonneg.mpr (norm_nonneg v)))
  have h0 : cfc Real.sqrt (rankOne ℂ v v) = CFC.sqrt (rankOne ℂ v v) := by
    rw [CFC.sqrt_eq_real_sqrt _ hpos, cfcₙ_eq_cfc]
  rw [h0, CFC.sqrt_eq_iff _ _ hpos hpos', smul_mul_smul_comm, ContinuousLinearMap.mul_def,
    rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, smul_smul]
  by_cases hv : v = 0
  · subst hv
    simp
  · have hc : ((‖v‖⁻¹ : ℝ) : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      field_simp
    calc _ = (1 : ℂ) • rankOne ℂ v v := by rw [← hc]; rfl
         _ = _ := one_smul ℂ _

end Wilde.Core
