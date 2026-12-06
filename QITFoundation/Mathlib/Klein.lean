/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Mathlib.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.GeneralizedKleinInequality
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy

/-!
# Klein's inequality

`D(ρ ‖ σ) ≥ 0` for density operators under the support condition `supp ρ ⊆ supp σ` (Nielsen & Chuang,
Theorem 11.7; Wilde, Theorem 11.8.2). Without the support condition the real-valued `D` can be
negative (`docs/OWNER-DECISIONS.md` D13), so the hypothesis is necessary.

The three statements (`IsDensityOp.quantumRelativeEntropy_nonneg_of_hasSupportLE`,
`IsDensityOp.quantumRelativeEntropy_nonneg` and `IsDensityOp.quantumRelativeEntropy_nonneg_of_generalizedKlein`)
are provided by AxQMLib; this file gives the supporting lemmas of Nielsen & Chuang's route
(Theorem 11.7) and has no generalized Klein inequality.

## The proof (Nielsen & Chuang's route)

Take orthonormal eigenbases `ρ = ∑ pᵢ |bᵢ⟩⟨bᵢ|` and `σ = ∑ qⱼ |cⱼ⟩⟨cⱼ|`, and the overlaps
`Pᵢⱼ = |⟨bᵢ|cⱼ⟩|²`, a doubly stochastic matrix. Then (N&C eqs. (11.52)–(11.54))

  `D(ρ ‖ σ) = ∑ᵢ pᵢ log pᵢ - ∑ᵢ ∑ⱼ Pᵢⱼ pᵢ log qⱼ = ∑ᵢ ∑ⱼ Pᵢⱼ (pᵢ log pᵢ - pᵢ log qⱼ)`.

N&C bound `∑ⱼ Pᵢⱼ log qⱼ` by concavity of `log` and then apply the classical Theorem 11.1, whose proof
is `log x ≤ x - 1`. Here the concavity is used directly through that tangent-line bound, entry by
entry: `Pᵢⱼ (pᵢ log pᵢ - pᵢ log qⱼ) ≥ Pᵢⱼ (pᵢ - qⱼ)` (`Real.sub_le_mul_log_sub_mul_log`), and
`∑ᵢ ∑ⱼ Pᵢⱼ (pᵢ - qⱼ) = 1 - 1 = 0`. The support condition is exactly what makes `qⱼ > 0` whenever
`Pᵢⱼ > 0` and `pᵢ > 0`, so that `log qⱼ` is the true logarithm and not the junk `log 0 = 0`.
-/

open scoped InnerProductSpace
open InnerProductSpace

namespace Real

-- provenance: N&C proof of Theorem 11.1 (log x ≤ x - 1), weighted; the entrywise step of N&C Theorem 11.7.
/-- The entrywise step of Klein's inequality: `P (p - q) ≤ P (p log p - p log q)` for `P, p, q ≥ 0`,
provided `P > 0` and `p > 0` force `q > 0`. -/
theorem sub_le_mul_log_sub_mul_log {P p q : ℝ} (hP : 0 ≤ P) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < P → 0 < p → 0 < q) : P * (p - q) ≤ P * (p * log p - p * log q) := by
  rcases hP.eq_or_lt with hP0 | hPpos
  · rw [← hP0]; simp
  rcases hp.eq_or_lt with hp0 | hppos
  · rw [← hp0]
    nlinarith [mul_nonneg hP hq]
  have hqpos := h hPpos hppos
  refine mul_le_mul_of_nonneg_left ?_ hP
  have h1 := log_le_sub_one_of_pos (div_pos hqpos hppos)
  rw [log_div hqpos.ne' hppos.ne'] at h1
  have h2 : p * (log q - log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h1 hp
  have h3 : p * (q / p - 1) = q - p := by field_simp
  nlinarith [h2, h3]

end Real

namespace ContinuousLinearMap

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

-- provenance: N&C Theorem 11.7, eqs. (11.52)-(11.53) (⟨i| log σ |i⟩ = ∑ⱼ log(qⱼ) Pᵢⱼ), for any f.
/-- `re Tr(f(σ) ρ) = ∑ᵢ ∑ⱼ |⟨bᵢ|cⱼ⟩|² pᵢ f(qⱼ)` in orthonormal eigenbases `b` of `ρ` and `c` of `σ`. -/
theorem re_trace_cfc_comp_eq_sum {ρ σ : E →L[ℂ] E} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ E) {p : ι → ℝ} (hb : ∀ i, ρ (b i) = (p i : ℂ) • b i)
    (c : OrthonormalBasis κ ℂ E) {q : κ → ℝ} (hc : ∀ j, σ (c j) = (q j : ℂ) • c j) (f : ℝ → ℝ) :
    RCLike.re (LinearMap.trace ℂ E ((cfc f σ).toLinearMap ∘ₗ ρ.toLinearMap)) =
      ∑ i, ∑ j, ‖⟪b i, c j⟫_ℂ‖ ^ 2 * (p i * f (q j)) := by
  rw [LinearMap.trace_eq_sum_inner _ b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, coe_coe, coe_coe, hb i, map_smul, cfc_eq_sum_rankOne_of_eigenbasis c hc f,
    sum_apply, inner_smul_right, inner_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right,
    ← inner_conj_symm (c j) (b i), RCLike.conj_mul]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  simp [sq]
  ring

-- provenance: a density operator with positive eigenvalues has trivial kernel (supp σ = H); N&C §11.3.1.
/-- If all eigenvalues of the density operator `σ` are positive, `σ` supports every operator. -/
theorem HasSupportLE.of_eigenvalues_pos {ρ σ : E →L[ℂ] E} (hσ : σ.IsDensityOp)
    (hpos : ∀ j, 0 < hσ.isSymmetric.eigenvalues rfl j) : HasSupportLE ρ σ := by
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hc := hσ.isSymmetric.apply_eigenvectorBasis rfl
  have h0 : ∀ j, ⟪hσ.isSymmetric.eigenvectorBasis rfl j, x⟫_ℂ = 0 := fun j => by
    have h1 := hσ.isSymmetric (hσ.isSymmetric.eigenvectorBasis rfl j) x
    rw [hx, inner_zero_right, hc j, inner_smul_left, RCLike.conj_ofReal] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact ((hpos j).ne' (RCLike.ofReal_eq_zero.mp h2)).elim
    · exact h2
  have hx0 : x = 0 := by
    rw [← (hσ.isSymmetric.eigenvectorBasis rfl).sum_repr' x]
    simp [h0]
  rw [hx0]
  exact Submodule.zero_mem _

end Helpers

section DropIns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

end DropIns

end ContinuousLinearMap
