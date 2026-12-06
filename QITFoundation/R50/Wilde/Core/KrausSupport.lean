-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import QITFoundation.Mathlib.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum

/-!
# Support transfer through a Kraus sum

`supp ρ ⊆ supp σ ⇒ supp (∑ KᵢρKᵢ†) ⊆ supp (∑ KᵢσKᵢ†)` for positive `σ`: the hypothesis of the
support-aware Proposition 11.8.2 at the outputs of a channel (Wilde, *Quantum Information Theory*,
Theorem 11.9.5). Port of the the Wilde formalization file `Wilde.Core.KrausSupport` onto upstream Mathlib.
-/

open ContinuousLinearMap
open scoped InnerProductSpace


namespace Wilde.Core

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {ι : Type*} [Fintype ι]

-- provenance: wilde-port. Wilde Def. 11.8.1 (supp = ker^⊥) and Thm. 11.9.5 (support condition at
-- the channel outputs); positivity of σ is what lets `σ (Kᵢ† u) = 0` be read off a vanishing sum.
/-- **Support transfer through a Kraus sum**: `supp ρ ⊆ supp σ ⇒ supp (∑ KᵢρKᵢ†) ⊆ supp (∑ KᵢσKᵢ†)`
for positive `σ`. If `∑ Kᵢ σ Kᵢ† u = 0`, then `∑ re ⟪Kᵢ† u, σ (Kᵢ† u)⟫ = 0` is a sum of nonnegative
terms, so each `σ (Kᵢ† u) = 0`, hence `ρ (Kᵢ† u) = 0` and `∑ Kᵢ ρ Kᵢ† u = 0`. -/
theorem hasSupportLE_krausSumₗ (E : ι → H →L[ℂ] K) {ρ σ : H →L[ℂ] H} (hσ : σ.IsPositive)
    (h : HasSupportLE ρ σ) : HasSupportLE (krausSumₗ E ρ) (krausSumₗ E σ) := by
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu ⊢
  rw [krausSumₗ_apply] at hu ⊢
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply] at hu ⊢
  have hnn : ∀ i, 0 ≤ RCLike.re ⟪adjoint (E i) u, σ (adjoint (E i) u)⟫_ℂ := fun i =>
    hσ.re_inner_nonneg_right (adjoint (E i) u)
  have hsum : ∑ i, RCLike.re ⟪adjoint (E i) u, σ (adjoint (E i) u)⟫_ℂ = 0 := by
    have h0 : ⟪u, ∑ i, E i (σ (adjoint (E i) u))⟫_ℂ = 0 := by rw [hu, inner_zero_right]
    rw [inner_sum] at h0
    have h1 : ∀ i, ⟪u, E i (σ (adjoint (E i) u))⟫_ℂ = ⟪adjoint (E i) u, σ (adjoint (E i) u)⟫_ℂ :=
      fun i => (ContinuousLinearMap.adjoint_inner_left (E i) _ u).symm
    simp_rw [h1] at h0
    rw [← map_sum, h0, map_zero]
  have hterm : ∀ i, RCLike.re ⟪adjoint (E i) u, σ (adjoint (E i) u)⟫_ℂ = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp hsum i (Finset.mem_univ i)
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : σ (adjoint (E i) u) = 0 :=
    apply_eq_zero_of_re_inner_self_eq_zero ((ContinuousLinearMap.nonneg_iff_isPositive).mpr hσ)
      (hterm i)
  have h2 : ρ (adjoint (E i) u) = 0 := by
    have hmem : adjoint (E i) u ∈ LinearMap.ker (ρ : H →ₗ[ℂ] H) :=
      h (by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact h1)
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
  rw [h2, map_zero]

end Wilde.Core
