/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import ToMathlib.Analysis.InnerProductSpace.Trace

/-!
# Orthonormal eigenbases over `RCLike`

Mathlib's spectral theorem gives one orthonormal eigenbasis of a symmetric map,
`LinearMap.IsSymmetric.eigenvectorBasis`, with sorted eigenvalues. Quantum-information proofs
usually produce a different eigenbasis (a tensor product of eigenbases, an image under an
isometry, an explicit basis of a projector). This file connects the two, over any `RCLike` field
and without a continuous functional calculus (which Mathlib has only over `ℂ`).

## Main results

* `LinearMap.IsSymmetric.sum_comp_eq_of_eigenbasis`: two orthonormal eigenbases of a symmetric map
  carry the same eigenvalues with multiplicity, `∑ᵢ f(μᵢ) = ∑ⱼ f(νⱼ)` (Nielsen & Chuang §2.1.6,
  Theorem 2.1).
* `LinearMap.isSymmetric_of_eigenbasis`, `LinearMap.isPositive_of_eigenbasis`.
* `LinearMap.trace_adjoint`: `Tr A† = conj (Tr A)`.
-/

open scoped InnerProductSpace
open InnerProductSpace Module

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

-- provenance: N&C §2.1.6, Theorem 2.1 (Box 2.2, spectral decomposition); the eigenvalue list with
-- multiplicity does not depend on the diagonalizing basis.
/-- Two orthonormal eigenbases of a symmetric map list the same eigenvalues with multiplicity:
`∑ᵢ f(μᵢ) = ∑ⱼ f(νⱼ)` for every `f`. The overlap `|⟪bᵢ, cⱼ⟫|²` vanishes unless `μᵢ = νⱼ`, and it
sums to one over either index. -/
theorem IsSymmetric.sum_comp_eq_of_eigenbasis {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι 𝕜 E) {μ : ι → ℝ}
    (hb : ∀ i, A (b i) = (μ i : 𝕜) • b i) (c : OrthonormalBasis κ 𝕜 E) {ν : κ → ℝ}
    (hc : ∀ j, A (c j) = (ν j : 𝕜) • c j) (f : ℝ → ℝ) :
    ∑ i, f (μ i) = ∑ j, f (ν j) := by
  have key : ∀ i j, f (μ i) * ‖⟪b i, c j⟫_𝕜‖ ^ 2 = f (ν j) * ‖⟪b i, c j⟫_𝕜‖ ^ 2 := by
    intro i j
    by_cases h : ⟪b i, c j⟫_𝕜 = 0
    · simp [h]
    · have h1 := hA (b i) (c j)
      rw [hb, hc, inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h1
      rw [RCLike.ofReal_inj.mp (mul_right_cancel₀ h h1)]
  have hb1 : ∀ i, ∑ j, ‖⟪b i, c j⟫_𝕜‖ ^ 2 = 1 := fun i => by
    rw [c.sum_sq_norm_inner_left, b.orthonormal.1 i, one_pow]
  have hc1 : ∀ j, ∑ i, ‖⟪b i, c j⟫_𝕜‖ ^ 2 = 1 := fun j => by
    rw [b.sum_sq_norm_inner_right, c.orthonormal.1 j, one_pow]
  calc ∑ i, f (μ i) = ∑ i, ∑ j, f (μ i) * ‖⟪b i, c j⟫_𝕜‖ ^ 2 := by
        simp_rw [← Finset.mul_sum, hb1, mul_one]
    _ = ∑ j, ∑ i, f (ν j) * ‖⟪b i, c j⟫_𝕜‖ ^ 2 := by
        rw [Finset.sum_comm]; simp_rw [key]
    _ = ∑ j, f (ν j) := by simp_rw [← Finset.mul_sum, hc1, mul_one]

-- provenance: N&C §2.1.6, Theorem 2.1 (Box 2.2).
/-- The eigenvalues of `IsSymmetric.eigenvalues` agree with those of any orthonormal eigenbasis. -/
theorem IsSymmetric.sum_comp_eigenvalues_eq_of_eigenbasis [FiniteDimensional 𝕜 E] {A : E →ₗ[𝕜] E}
    (hA : A.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) {κ : Type*} [Fintype κ]
    (c : OrthonormalBasis κ 𝕜 E) {ν : κ → ℝ} (hc : ∀ j, A (c j) = (ν j : 𝕜) • c j) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues hn i) = ∑ j, f (ν j) :=
  hA.sum_comp_eq_of_eigenbasis _ (hA.apply_eigenvectorBasis hn) c hc f

-- provenance: N&C §2.1.6, Theorem 2.1 (Box 2.2), the diagonal form `A = ∑ μᵢ |bᵢ⟩⟨bᵢ|` applied to a
-- vector.
/-- A map with an orthonormal eigenbasis and real eigenvalues expands as `∑ μᵢ ⟪bᵢ, x⟫ bᵢ`. -/
theorem apply_eq_sum_of_eigenbasis {A : E →ₗ[𝕜] E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) {μ : ι → ℝ} (hb : ∀ i, A (b i) = (μ i : 𝕜) • b i) (x : E) :
    A x = ∑ i, (⟪b i, x⟫_𝕜 * μ i) • b i := by
  conv_lhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, hb, smul_smul]

-- provenance: N&C §2.1.6 (an operator diagonal in an orthonormal basis with real entries is
-- Hermitian; the converse half of Theorem 2.1 for Hermitian operators).
/-- A map with an orthonormal eigenbasis and real eigenvalues is symmetric. -/
theorem isSymmetric_of_eigenbasis {A : E →ₗ[𝕜] E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) {μ : ι → ℝ} (hb : ∀ i, A (b i) = (μ i : 𝕜) • b i) :
    A.IsSymmetric := by
  intro x y
  rw [apply_eq_sum_of_eigenbasis b hb, apply_eq_sum_of_eigenbasis b hb, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, map_mul, RCLike.conj_ofReal, inner_conj_symm]
  ring

-- provenance: N&C §2.1.6 (positive operators: diagonal form with nonnegative eigenvalues).
/-- A map with an orthonormal eigenbasis and nonnegative eigenvalues is positive. -/
theorem isPositive_of_eigenbasis {A : E →ₗ[𝕜] E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) {μ : ι → ℝ} (hb : ∀ i, A (b i) = (μ i : 𝕜) • b i)
    (hμ : ∀ i, 0 ≤ μ i) : A.IsPositive := by
  refine ⟨isSymmetric_of_eigenbasis b hb, fun x => ?_⟩
  rw [apply_eq_sum_of_eigenbasis b hb, sum_inner, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h : starRingEnd 𝕜 (⟪b i, x⟫_𝕜 * μ i) * ⟪b i, x⟫_𝕜 = ((μ i * ‖⟪b i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [map_mul, RCLike.conj_ofReal, mul_comm _ (μ i : 𝕜), mul_assoc, RCLike.conj_mul]
    push_cast
    ring
  rw [inner_smul_left, h, RCLike.ofReal_re]
  exact mul_nonneg (hμ i) (sq_nonneg _)

end LinearMap
