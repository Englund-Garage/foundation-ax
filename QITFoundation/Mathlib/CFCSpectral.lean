/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import ToMathlib.Analysis.InnerProductSpace.CFC

/-!
# The functional calculus of an operator in an eigenbasis

For a self-adjoint operator `A` on a finite-dimensional complex inner product space with an
orthonormal eigenbasis `bᵢ` and real eigenvalues `μᵢ`, the continuous functional calculus is
`f(A) = ∑ᵢ f(μᵢ) |bᵢ⟩⟨bᵢ|` (Nielsen & Chuang §2.1.8, "operator functions"). Mathlib proves this for
Hermitian matrices (`Matrix.IsHermitian.cfc_eq`); this file proves it for operators, for every
`f : ℝ → ℝ`, since the spectrum is finite.

## Main results

* `ContinuousLinearMap.finite_real_spectrum`: the real spectrum of an operator is finite.
* `IsSelfAdjoint.cfc_apply_of_apply_eq_smul`: `f(A) v = f(μ) v` when `A v = μ v`.
* `ContinuousLinearMap.cfc_eq_sum_rankOne_of_eigenbasis`: `f(A) = ∑ᵢ f(μᵢ) |bᵢ⟩⟨bᵢ|`.
* `ContinuousLinearMap.trace_cfc_eq_sum_of_eigenbasis`: `Tr f(A) = ∑ᵢ f(μᵢ)`.
* `ContinuousLinearMap.exists_eigenbasis`: a self-adjoint operator has a real orthonormal eigenbasis.
-/

open scoped InnerProductSpace
open InnerProductSpace

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

-- provenance: finite dimension (N&C §2.1.5: an operator has finitely many eigenvalues); proof by
-- transport of Mathlib's Module.End.finite_spectrum.
/-- The real spectrum of an operator on a finite-dimensional space is finite. -/
theorem ContinuousLinearMap.finite_real_spectrum (A : E →L[ℂ] E) : (spectrum ℝ A).Finite := by
  have hC : (spectrum ℂ A).Finite := by
    rw [← AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap E).symm A]
    exact Module.End.finite_spectrum _
  rw [← spectrum.preimage_algebraMap ℂ]
  exact hC.preimage Complex.ofReal_injective.injOn

-- provenance: N&C §2.1.8 (f(A) acts on the eigenvector |a⟩ as f(a)).
/-- The functional calculus acts on an eigenvector by `f` of its eigenvalue. Every `f` is allowed,
since the spectrum is finite: write `f = k · (x - μ) + f(μ)` and use multiplicativity. -/
theorem IsSelfAdjoint.cfc_apply_of_apply_eq_smul {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (f : ℝ → ℝ) {v : E} {μ : ℝ} (hv : A v = (μ : ℂ) • v) : cfc f A v = (f μ : ℂ) • v := by
  have hfin := A.finite_real_spectrum
  set k : ℝ → ℝ := fun x => (f x - f μ) / (x - μ) with hk
  have hf : f = fun x => k x * (x - μ) + f μ := by
    funext x
    by_cases hx : x = μ
    · subst hx; simp
    · have : x - μ ≠ 0 := sub_ne_zero.mpr hx
      simp only [hk]
      field_simp
      ring
  rw [hf, cfc_add_const (f μ) _ A (hfin.continuousOn _) hA,
    cfc_mul k (fun x => x - μ) A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_sub (fun x => x) (fun _ => μ) A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_id' ℝ A hA, cfc_const μ A hA]
  have hsmul : ∀ (r : ℝ) (x : E), (algebraMap ℝ (E →L[ℂ] E) r) x = (r : ℂ) • x := fun r x => by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]; rfl
  simp [hv, hsmul]

namespace ContinuousLinearMap

variable {ι : Type*} [Fintype ι]

-- provenance: N&C §2.1.6, Theorem 2.1 (Box 2.2, spectral decomposition A = ∑ λ |λ⟩⟨λ|).
omit [FiniteDimensional ℂ E] in
/-- The spectral decomposition `A = ∑ᵢ μᵢ |bᵢ⟩⟨bᵢ|` in a real orthonormal eigenbasis. -/
theorem eq_sum_rankOne_of_eigenbasis {A : E →L[ℂ] E} (b : OrthonormalBasis ι ℂ E) {μ : ι → ℝ}
    (h : ∀ i, A (b i) = (μ i : ℂ) • b i) : A = ∑ i, (μ i : ℂ) • rankOne ℂ (b i) (b i) := by
  classical
  refine coe_injective (b.toBasis.ext fun j => ?_)
  simp [h, rankOne_apply, b.inner_eq_ite]

-- provenance: N&C §2.1.6 (an operator diagonal in an orthonormal basis with real eigenvalues is
-- Hermitian).
/-- An operator with a real orthonormal eigenbasis is self-adjoint. -/
theorem isSelfAdjoint_of_eigenbasis {A : E →L[ℂ] E} (b : OrthonormalBasis ι ℂ E) {μ : ι → ℝ}
    (h : ∀ i, A (b i) = (μ i : ℂ) • b i) : IsSelfAdjoint A := by
  have key : IsSelfAdjoint (∑ i, (μ i : ℂ) • rankOne ℂ (b i) (b i)) := by
    refine isSelfAdjoint_sum _ fun i _ => ?_
    have h1 : IsSelfAdjoint (rankOne ℂ (b i) (b i)) :=
      (InnerProductSpace.isPositive_rankOne_self (b i)).isSelfAdjoint
    rw [IsSelfAdjoint, star_smul, h1.star_eq, Complex.star_def, Complex.conj_ofReal]
  rwa [← eq_sum_rankOne_of_eigenbasis b h] at key

-- provenance: N&C §2.1.8 (f(A) = ∑ f(a) |a⟩⟨a|).
/-- `f(A) = ∑ᵢ f(μᵢ) |bᵢ⟩⟨bᵢ|` for any real orthonormal eigenbasis of `A`. -/
theorem cfc_eq_sum_rankOne_of_eigenbasis {A : E →L[ℂ] E} (b : OrthonormalBasis ι ℂ E) {μ : ι → ℝ}
    (h : ∀ i, A (b i) = (μ i : ℂ) • b i) (f : ℝ → ℝ) :
    cfc f A = ∑ i, (f (μ i) : ℂ) • rankOne ℂ (b i) (b i) := by
  classical
  have hA := isSelfAdjoint_of_eigenbasis b h
  refine coe_injective (b.toBasis.ext fun j => ?_)
  simp [hA.cfc_apply_of_apply_eq_smul f (h j), rankOne_apply, b.inner_eq_ite]

-- provenance: Wilde Exercise 11.1.1 (entropy as a function of the eigenvalues); N&C §11.3.
/-- `Tr f(A) = ∑ᵢ f(μᵢ)` for any real orthonormal eigenbasis of `A`. -/
theorem trace_cfc_eq_sum_of_eigenbasis {A : E →L[ℂ] E} (b : OrthonormalBasis ι ℂ E) {μ : ι → ℝ}
    (h : ∀ i, A (b i) = (μ i : ℂ) • b i) (f : ℝ → ℝ) :
    LinearMap.trace ℂ E (cfc f A).toLinearMap = ∑ i, (f (μ i) : ℂ) := by
  have hA := isSelfAdjoint_of_eigenbasis b h
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  classical
  rw [coe_coe, hA.cfc_apply_of_apply_eq_smul f (h i), inner_smul_right, b.inner_eq_ite]
  simp

-- provenance: N&C §2.1.6, Theorem 2.1 (spectral decomposition of a normal operator); Mathlib's
-- LinearMap.IsSymmetric.eigenvectorBasis.
/-- A self-adjoint operator has a real orthonormal eigenbasis (the spectral theorem). -/
theorem exists_eigenbasis {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E) (μ : Fin (Module.finrank ℂ E) → ℝ),
      ∀ i, A (b i) = (μ i : ℂ) • b i := by
  have hT := (isSelfAdjoint_iff_isSymmetric).mp hA
  refine ⟨hT.eigenvectorBasis rfl, hT.eigenvalues rfl, fun i => ?_⟩
  rw [← coe_coe]
  exact hT.apply_eigenvectorBasis rfl i

end ContinuousLinearMap

end Spectral

namespace IsSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {T : E →L[ℂ] E} {n : ℕ}

section cfcAuxOp

variable (hT : IsSelfAdjoint T) (hn : Module.finrank ℂ E = n)

end cfcAuxOp

end IsSelfAdjoint
