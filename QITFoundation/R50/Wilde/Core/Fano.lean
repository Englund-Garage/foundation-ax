/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.SpecialFunctions.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import ToMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fin.VecNotation
import QITFoundation.R50.Wilde.Core.CondEntropy

/-! # Sharp Fano inequality
The fibrewise entropy bound and Jensen's inequality give Wilde §2.2's sharp
bound, including null fibres. Entropies use natural logarithms.
-/
set_option linter.unusedSectionVars false
open Finset
namespace Wilde
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Probability that the decoder guesses incorrectly under a normalized law. -/
noncomputable def errProb (p : ι × κ → ℝ) (g : κ → ι) : ℝ := 1 - ∑ y, p (g y, y)

/-- A nonnegative law has a nonnegative second marginal. -/
theorem marginalSnd_nonneg (p : ι × κ → ℝ) (hp : ∀ q, 0 ≤ p q) (y : κ) :
    0 ≤ marginalSnd p y :=
  Finset.sum_nonneg fun x _ => hp (x, y)

/-- Each entry is at most its fibre mass. -/
theorem le_marginalSnd (p : ι × κ → ℝ) (hp : ∀ q, 0 ≤ p q) (x : ι) (y : κ) :
    p (x, y) ≤ marginalSnd p y :=
  Finset.single_le_sum (f := fun z : ι => p (z, y)) (fun z _ => hp (z, y)) (Finset.mem_univ x)

/-- Entries on a null fibre vanish. -/
theorem eq_zero_of_marginalSnd_eq_zero (p : ι × κ → ℝ) (hp : ∀ q, 0 ≤ p q) {y : κ}
    (hy : marginalSnd p y = 0) (x : ι) : p (x, y) = 0 :=
  le_antisymm (hy ▸ le_marginalSnd p hp x y) (hp (x, y))

/-- Marginalization preserves normalization. -/
theorem sum_marginalSnd (p : ι × κ → ℝ) (hp1 : ∑ q, p q = 1) :
    ∑ y : κ, marginalSnd p y = 1 := by
  rw [← hp1, Fintype.sum_prod_type]
  simp only [marginalSnd]
  exact Finset.sum_comm

private theorem fibreErr_mem_Icc (p : ι × κ → ℝ) (hp : ∀ q, 0 ≤ p q) (g : κ → ι) (y : κ) :
    1 - p (g y, y) / marginalSnd p y ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : 0 ≤ marginalSnd p y := marginalSnd_nonneg p hp y
  have hnn : 0 ≤ p (g y, y) / marginalSnd p y := div_nonneg (hp (g y, y)) hm
  refine Set.mem_Icc.mpr ⟨?_, by linarith⟩
  rcases hm.eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · have : p (g y, y) / marginalSnd p y ≤ 1 :=
      (div_le_one h).mpr (le_marginalSnd p hp (g y) y)
    linarith

private theorem weighted_entropy_fibre_le (p : ι × κ → ℝ) (hp : ∀ q, 0 ≤ p q) (g : κ → ι)
    (y : κ) :
    marginalSnd p y * Real.entropy (fun x => p (x, y) / marginalSnd p y)
      ≤ marginalSnd p y *
          Real.qaryEntropy (Fintype.card ι) (1 - p (g y, y) / marginalSnd p y) := by
  rcases (marginalSnd_nonneg p hp y).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ h.le
    have hmarg : ∑ x : ι, p (x, y) = marginalSnd p y := rfl
    have hsum : ∑ x : ι, p (x, y) / marginalSnd p y = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, hmarg]
      exact mul_inv_cancel₀ h.ne'
    exact Real.entropy_le_qaryEntropy (fun x => div_nonneg (hp (x, y)) h.le) hsum (g y)

private theorem weight_mul_fibreErr (p : ι × κ → ℝ) (hp : ∀ q, 0 ≤ p q) (g : κ → ι) (y : κ) :
    marginalSnd p y * (1 - p (g y, y) / marginalSnd p y)
      = marginalSnd p y - p (g y, y) := by
  rcases (marginalSnd_nonneg p hp y).eq_or_lt with h | h
  · have hm0 : marginalSnd p y = 0 := h.symm
    rw [hm0, eq_zero_of_marginalSnd_eq_zero p hp hm0 (g y)]
    norm_num
  · field_simp

/-- Sharp Fano inequality, with the binary entropy and logarithmic term packaged
as q-ary entropy (Wilde §2.2; Nielsen and Chuang §11.1). -/
theorem fano [Nonempty ι] (p : ι × κ → ℝ) (hp : ∀ q, 0 ≤ p q) (hp1 : ∑ q, p q = 1)
    (g : κ → ι) :
    condEntropy p ≤ Real.qaryEntropy (Fintype.card ι) (errProb p g) := by
  have hstep : condEntropy p
      ≤ ∑ y : κ, marginalSnd p y *
          Real.qaryEntropy (Fintype.card ι) (1 - p (g y, y) / marginalSnd p y) :=
    Finset.sum_le_sum fun y _ => weighted_entropy_fibre_le p hp g y
  have hjensen : (∑ y : κ, marginalSnd p y •
        Real.qaryEntropy (Fintype.card ι) (1 - p (g y, y) / marginalSnd p y))
      ≤ Real.qaryEntropy (Fintype.card ι)
          (∑ y : κ, marginalSnd p y • (1 - p (g y, y) / marginalSnd p y)) :=
    (Real.strictConcaveOn_qaryEntropy (q := Fintype.card ι)).concaveOn.le_map_sum
      (fun y _ => marginalSnd_nonneg p hp y) (sum_marginalSnd p hp1)
      (fun y _ => fibreErr_mem_Icc p hp g y)
  have hcollapse : (∑ y : κ, marginalSnd p y • (1 - p (g y, y) / marginalSnd p y))
      = errProb p g := by
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl fun y _ => weight_mul_fibreErr p hp g y,
      Finset.sum_sub_distrib, sum_marginalSnd p hp1]
    rfl
  rw [hcollapse] at hjensen
  simp only [smul_eq_mul] at hjensen
  exact hstep.trans hjensen
end Wilde
