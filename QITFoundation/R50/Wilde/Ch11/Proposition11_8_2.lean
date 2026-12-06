/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture

/-!
# Wilde Proposition 11.8.2: monotonicity in the second argument

These results concern real-valued relative entropy. The support-compatible theorem
includes rank-deficient positive operators, using strictly positive identity shifts.
The unsupported extended-real infinity branch is not asserted here: totalizing
`log 0 = 0` makes the unrestricted real-valued statement false.
-/

namespace Wilde.Ch11

open ContinuousLinearMap
open scoped ComplexOrder

/-- Monotonicity in the reference operator when the smaller reference is strictly positive. -/
theorem quantumRelativeEntropy_le_of_le_right' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [IsScalarTower ℝ ℂ (E →L[ℂ] E)] {ρ σ σ' : E →L[ℂ] E} (hρ : 0 ≤ ρ)
    (hσ : IsStrictlyPositive σ) (hσσ' : σ ≤ σ') :
    quantumRelativeEntropy ρ σ' ≤ quantumRelativeEntropy ρ σ :=
  quantumRelativeEntropy_le_of_le_right hρ hσ hσσ'

open Filter Topology

/-- Monotonicity on the finite, support-compatible branch, including singular references. -/
theorem quantumRelativeEntropy_le_of_le_right_of_hasSupportLE {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] [IsScalarTower ℝ ℂ (E →L[ℂ] E)]
    {ρ σ σ' : E →L[ℂ] E} (hρ : ρ.IsPositive) (hσ : σ.IsPositive)
    (hσ' : σ'.IsPositive) (horder : σ ≤ σ') (hsupp : ρ.HasSupportLE σ) :
    quantumRelativeEntropy ρ σ' ≤ quantumRelativeEntropy ρ σ := by
  have hz : (0 : E →L[ℂ] E).HasSupportLE (σ' - σ) := by
    intro x hx
    simp
  have hsupp' : ρ.HasSupportLE σ' := by
    have h := hasSupportLE_add hσ
      ((nonneg_iff_isPositive).mp (sub_nonneg.mpr horder)) hsupp hz
    convert h using 1 <;> abel
  refine le_of_tendsto_of_tendsto
    (tendsto_quantumRelativeEntropy_add_smul_one hρ.isSelfAdjoint hσ'.isSelfAdjoint hsupp')
    (tendsto_quantumRelativeEntropy_add_smul_one hρ.isSelfAdjoint hσ.isSelfAdjoint hsupp) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : (0 : ℝ) < ε := hε
  apply quantumRelativeEntropy_le_of_le_right'
  · rw [Complex.coe_smul]
    exact (isStrictlyPositive_add_smul_one ((nonneg_iff_isPositive).mpr hρ) hεpos).nonneg
  · rw [Complex.coe_smul]
    exact isStrictlyPositive_add_smul_one ((nonneg_iff_isPositive).mpr hσ) hεpos
  · simpa [add_comm] using add_le_add_right horder ((ε : ℂ) • (1 : E →L[ℂ] E))

end Wilde.Ch11
