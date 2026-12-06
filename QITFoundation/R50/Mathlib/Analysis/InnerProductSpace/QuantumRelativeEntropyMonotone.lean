/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Written from Nielsen & Chuang and Wilde on upstream Mathlib.
-/
-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ToMathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyMonotone

/-!
# Monotonicity of the quantum relative entropy under the partial trace

R50 drop-in for the fork file `Mathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyMonotone`.

## Main result

* `ContinuousLinearMap.quantumRelativeEntropy_partialTraceRight_le_of_hasSupportLE`:
  `D(Tr_F ρ ‖ Tr_F σ) ≤ D(ρ ‖ σ)` for positive `ρ, σ` on `E ⊗ F` with `supp ρ ⊆ supp σ`
  (Nielsen & Chuang, Theorem 11.17, the finite branch).

## Route

No joint-convexity theorem is available in ax-foundations, so the strictly positive case is proved
here directly, by Petz's resolvent argument written without the relative modular operator:

1. **Variational formula.** For `ρ, σ` with positive spectra (eigenbases `eⱼ`, `fᵢ`, eigenvalues
   `pⱼ`, `qᵢ`) and `t > 0`, the functional
   `Φₜ(Z) = 2 Re Tr(Z ρ) - Re Tr(Z Z† σ) - t Re Tr(Z† Z ρ)` is bounded by, and attains,
   `∑ᵢⱼ |⟨fᵢ, eⱼ⟩|² pⱼ² / (qᵢ + t pⱼ)` (`resolventFunctional_le`,
   `exists_resolventFunctional_eq`): in coordinates it is a sum of concave quadratics.
2. **Partial trace.** `Φₜ` for `(ρ, σ)` at `Z ⊗ 1` equals `Φₜ` for `(Tr_F ρ, Tr_F σ)` at `Z`
   (`resolventFunctional_map_id`), so the resolvent sums of the marginals are dominated by those
   of the joint pair.
3. **From resolvents to logarithms.** `D(ρ‖σ) = ∑ᵢⱼ |⟨fᵢ, eⱼ⟩|² pⱼ (log pⱼ - log qᵢ)`
   (`quantumRelativeEntropy_eq_sum`), and `-log x = ∫₀^∞ (1/(x+t) - 1/(1+t)) dt`, used through the
   derivative in the upper limit (`sum_mul_log_sub_le_of_resolvent`), transfers the comparison of
   resolvent sums to the relative entropies; the traces agree because the partial trace preserves
   the trace.

The general (faithful finite branch) statement then follows by the identity shift `ε • 1` and the
limit `tendsto_quantumRelativeEntropy_add_smul_one`, as in the delivered docstring.
-/

open Module InnerProductSpace Set Filter
open scoped TensorProduct Topology ComplexOrder

namespace ContinuousLinearMap

namespace R50Aux

/-! ### From resolvent sums to logarithmic sums (pure real analysis) -/

/-- `∑ c p (log(q + T p) - log p)` has derivative `∑ c p² / (q + T p)` at every `T ≥ 0`. -/
theorem hasDerivAt_sum_mul_log_add_mul {γ : Type*} [Fintype γ] (c p q : γ → ℝ)
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) {T : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun T => ∑ a, c a * p a * (Real.log (q a + T * p a) - Real.log (p a)))
      (∑ a, c a * p a ^ 2 / (q a + T * p a)) T := by
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hpos : 0 < q a + T * p a := by have := hp a; have := hq a; positivity
  have hlin : HasDerivAt (fun T => q a + T * p a) (p a) T := by
    simpa using ((hasDerivAt_id T).mul_const (p a)).const_add (q a)
  have h := ((hlin.log hpos.ne').sub_const (Real.log (p a))).const_mul (c a * p a)
  convert h using 1
  field_simp

/-- **Resolvent comparison implies relative-entropy comparison** (pure real form). If two finite
weighted families with positive parameters have equal mass `∑ c p` and their resolvent sums
`∑ c p² / (q + t p)` compare for every `t > 0`, then so do their sums `∑ c p (log p - log q)`. This
is `-log x = ∫₀^∞ (1/(x+t) - 1/(1+t)) dt` read through its derivative in the upper limit. -/
theorem sum_mul_log_sub_le_of_resolvent {α β : Type*} [Fintype α] [Fintype β]
    {c p q : α → ℝ} {c' p' q' : β → ℝ}
    (hc : ∀ a, 0 ≤ c a) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hc' : ∀ a, 0 ≤ c' a) (hp' : ∀ a, 0 < p' a) (hq' : ∀ a, 0 < q' a)
    (hmass : ∑ a, c' a * p' a = ∑ a, c a * p a)
    (hres : ∀ t : ℝ, 0 < t →
      ∑ a, c' a * p' a ^ 2 / (q' a + t * p' a) ≤ ∑ a, c a * p a ^ 2 / (q a + t * p a)) :
    ∑ a, c' a * p' a * (Real.log (p' a) - Real.log (q' a)) ≤
      ∑ a, c a * p a * (Real.log (p a) - Real.log (q a)) := by
  set ψ : ℝ → ℝ := fun T =>
    (∑ a, c a * p a * (Real.log (q a + T * p a) - Real.log (p a))) -
      ∑ a, c' a * p' a * (Real.log (q' a + T * p' a) - Real.log (p' a)) with hψ
  have hderiv : ∀ T, 0 ≤ T → HasDerivAt ψ ((∑ a, c a * p a ^ 2 / (q a + T * p a)) -
      ∑ a, c' a * p' a ^ 2 / (q' a + T * p' a)) T := fun T hT =>
    (hasDerivAt_sum_mul_log_add_mul c p q hp hq hT).sub
      (hasDerivAt_sum_mul_log_add_mul c' p' q' hp' hq' hT)
  have hmono : MonotoneOn ψ (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun T => (∑ a, c a * p a ^ 2 / (q a + T * p a)) -
        ∑ a, c' a * p' a ^ 2 / (q' a + T * p' a))
      (fun T hT => (hderiv T hT).continuousAt.continuousWithinAt) (fun T hT => ?_) (fun T hT => ?_)
    · rw [interior_Ici] at hT
      exact (hderiv T (le_of_lt hT)).hasDerivWithinAt
    · rw [interior_Ici] at hT
      exact sub_nonneg.mpr (hres T hT)
  -- an upper bound `ψ T ≤ (∑ c q) / T` for `T > 0`
  have hbound : ∀ T, 0 < T → ψ T ≤ (∑ a, c a * q a) / T := by
    intro T hT
    have hsplit :
        (∑ a, c a * p a * (Real.log (q a + T * p a) - Real.log (p a)) =
          ∑ a, c a * p a * (Real.log (q a + T * p a) - Real.log (T * p a)) +
            (∑ a, c a * p a) * Real.log T) ∧
        (∑ a, c' a * p' a * (Real.log (q' a + T * p' a) - Real.log (p' a)) =
          ∑ a, c' a * p' a * (Real.log (q' a + T * p' a) - Real.log (T * p' a)) +
            (∑ a, c' a * p' a) * Real.log T) := by
      refine ⟨?_, ?_⟩ <;>
      · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Real.log_mul hT.ne' (by first | exact (hp a).ne' | exact (hp' a).ne')]
        ring
    have hup : ∀ a, c a * p a * (Real.log (q a + T * p a) - Real.log (T * p a)) ≤
        c a * q a / T := by
      intro a
      have hTp : 0 < T * p a := mul_pos hT (hp a)
      have hl : Real.log (q a + T * p a) - Real.log (T * p a) ≤ q a / (T * p a) := by
        rw [← Real.log_div (by have := hq a; positivity) hTp.ne']
        have := Real.log_le_sub_one_of_pos (show 0 < (q a + T * p a) / (T * p a) by
          have := hq a; positivity)
        have he : (q a + T * p a) / (T * p a) - 1 = q a / (T * p a) := by
          have := (hp a).ne'
          field_simp
          ring
        linarith
      have hcp : 0 ≤ c a * p a := mul_nonneg (hc a) (hp a).le
      calc c a * p a * (Real.log (q a + T * p a) - Real.log (T * p a))
          ≤ c a * p a * (q a / (T * p a)) := mul_le_mul_of_nonneg_left hl hcp
        _ = c a * q a / T := by
          have := (hp a).ne'
          field_simp
    have hlow : ∀ a, 0 ≤ c' a * p' a * (Real.log (q' a + T * p' a) - Real.log (T * p' a)) := by
      intro a
      refine mul_nonneg (mul_nonneg (hc' a) (hp' a).le) (sub_nonneg.mpr ?_)
      exact Real.log_le_log (mul_pos hT (hp' a)) (by linarith [hq' a])
    simp only [hψ]
    rw [hsplit.1, hsplit.2, hmass, Finset.sum_div]
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hup a
    have h2 := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hlow a
    linarith
  have h0 : ψ 0 = (∑ a, c' a * p' a * (Real.log (p' a) - Real.log (q' a))) -
      ∑ a, c a * p a * (Real.log (p a) - Real.log (q a)) := by
    simp only [hψ, zero_mul, add_zero]
    have e :
        (∑ a, c a * p a * (Real.log (q a) - Real.log (p a)) =
          -∑ a, c a * p a * (Real.log (p a) - Real.log (q a))) ∧
        (∑ a, c' a * p' a * (Real.log (q' a) - Real.log (p' a)) =
          -∑ a, c' a * p' a * (Real.log (p' a) - Real.log (q' a))) := by
      refine ⟨?_, ?_⟩ <;>
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    rw [e.1, e.2]
    ring
  have hK : 0 ≤ ∑ a, c a * q a := Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (hq a).le
  have hψ0 : ψ 0 ≤ 0 := by
    by_contra hneg
    push Not at hneg
    set K := ∑ a, c a * q a
    have hT : 0 < (K + 1) / ψ 0 := by positivity
    have h1 : ψ 0 ≤ ψ ((K + 1) / ψ 0) :=
      hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT.le) hT.le
    have h2 := hbound _ hT
    have h3 : K / ((K + 1) / ψ 0) < ψ 0 := by
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

/-! ### The variational functional -/

section Functional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The variational functional `Φₜ(Z) = 2 Re Tr(Z ρ) - Re Tr(Z Z† σ) - t Re Tr(Z† Z ρ)`, whose
supremum over `Z` is the resolvent sum `⟨ρ^{1/2}, (Δ_{σ,ρ} + t)⁻¹ ρ^{1/2}⟩` of Petz's proof. -/
noncomputable def resolventFunctional (t : ℝ) (ρ σ Z : H →ₗ[ℂ] H) : ℝ :=
  2 * RCLike.re (LinearMap.trace ℂ H (Z ∘ₗ ρ)) -
    RCLike.re (LinearMap.trace ℂ H ((Z ∘ₗ LinearMap.adjoint Z) ∘ₗ σ)) -
    t * RCLike.re (LinearMap.trace ℂ H ((LinearMap.adjoint Z ∘ₗ Z) ∘ₗ ρ))

/-- The variational functional in the eigenbases `e` of `ρ` and `f` of `σ`. -/
theorem resolventFunctional_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℂ H) (f : OrthonormalBasis κ ℂ H) {ρ σ : H →ₗ[ℂ] H}
    {p : ι → ℝ} {q : κ → ℝ}
    (hρ : ∀ j, ρ (e j) = (p j : ℂ) • e j) (hσ : ∀ i, σ (f i) = (q i : ℂ) • f i)
    (t : ℝ) (Z : H →ₗ[ℂ] H) :
    resolventFunctional t ρ σ Z = ∑ i, ∑ j,
      (2 * p j * RCLike.re (⟪e j, f i⟫_ℂ * ⟪f i, Z (e j)⟫_ℂ) -
        (q i + t * p j) * ‖⟪f i, Z (e j)⟫_ℂ‖ ^ 2) := by
  have h1 : RCLike.re (LinearMap.trace ℂ H (Z ∘ₗ ρ)) =
      ∑ i, ∑ j, p j * RCLike.re (⟪e j, f i⟫_ℂ * ⟪f i, Z (e j)⟫_ℂ) := by
    rw [LinearMap.trace_eq_sum_inner _ e, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.comp_apply, hρ, map_smul, inner_smul_right, ← f.sum_inner_mul_inner,
      Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => RCLike.re_ofReal_mul _ _
  have h2 : RCLike.re (LinearMap.trace ℂ H ((Z ∘ₗ LinearMap.adjoint Z) ∘ₗ σ)) =
      ∑ i, ∑ j, q i * ‖⟪f i, Z (e j)⟫_ℂ‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ f, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : ‖LinearMap.adjoint Z (f i)‖ ^ 2 = ∑ j, ‖⟪f i, Z (e j)⟫_ℂ‖ ^ 2 := by
      rw [← e.sum_sq_norm_inner_right]
      simp only [LinearMap.adjoint_inner_right, norm_inner_symm (Z (e _)) (f i)]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hσ, map_smul, map_smul, inner_smul_right,
      ← LinearMap.adjoint_inner_left, ← Finset.mul_sum, ← hw, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have h3 : RCLike.re (LinearMap.trace ℂ H ((LinearMap.adjoint Z ∘ₗ Z) ∘ₗ ρ)) =
      ∑ i, ∑ j, p j * ‖⟪f i, Z (e j)⟫_ℂ‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ e, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hρ, map_smul, map_smul, inner_smul_right,
      LinearMap.adjoint_inner_right, ← Finset.mul_sum, f.sum_sq_norm_inner_right,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [resolventFunctional, h1, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [FiniteDimensional ℂ H] in
/-- Parseval for the overlap weights: `∑ᵢ |⟨fᵢ, eⱼ⟩|² = 1`. -/
theorem sum_norm_inner_sq_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℂ H) (f : OrthonormalBasis κ ℂ H) (j : ι) :
    ∑ i, ‖⟪f i, e j⟫_ℂ‖ ^ 2 = 1 := by
  rw [f.sum_sq_norm_inner_right, e.norm_eq_one, one_pow]

end Functional

/-- `2 s Re(a z) - β |z|² ≤ s² |a|² / β` for `β > 0` (completing the square). -/
theorem two_mul_re_mul_sub_le (a z : ℂ) (s : ℝ) {β : ℝ} (hβ : 0 < β) :
    2 * s * RCLike.re (a * z) - β * ‖z‖ ^ 2 ≤ s ^ 2 * ‖a‖ ^ 2 / β := by
  rw [le_div_iff₀ hβ, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, RCLike.re_to_complex, Complex.mul_re]
  nlinarith [sq_nonneg (β * z.re - s * a.re), sq_nonneg (β * z.im + s * a.im)]

/-- The value of `2 s Re(a z) - β |z|²` at its maximiser `z = (s / β) c`, `a = conj c`. -/
theorem two_mul_re_conj_mul_sub_eq (c : ℂ) (s : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    2 * s * RCLike.re ((starRingEnd ℂ) c * (((s / β : ℝ) : ℂ) * c)) -
      β * ‖((s / β : ℝ) : ℂ) * c‖ ^ 2 = ‖c‖ ^ 2 * s ^ 2 / β := by
  rw [mul_left_comm, RCLike.conj_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
  simp [← Complex.ofReal_pow]
  field_simp
  ring

section Variational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (e : OrthonormalBasis ι ℂ H) (f : OrthonormalBasis κ ℂ H)
  {ρ σ : H →ₗ[ℂ] H} {p : ι → ℝ} {q : κ → ℝ}
  (hρ : ∀ j, ρ (e j) = (p j : ℂ) • e j) (hσ : ∀ i, σ (f i) = (q i : ℂ) • f i)
include hρ hσ

/-- Upper bound of the variational functional by the resolvent sum. -/
theorem resolventFunctional_le (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i) {t : ℝ} (ht : 0 < t)
    (Z : H →ₗ[ℂ] H) :
    resolventFunctional t ρ σ Z ≤
      ∑ i, ∑ j, ‖⟪f i, e j⟫_ℂ‖ ^ 2 * p j ^ 2 / (q i + t * p j) := by
  rw [resolventFunctional_eq_sum e f hρ hσ]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hβ : 0 < q i + t * p j := by have := hp j; have := hq i; positivity
  have h := two_mul_re_mul_sub_le (⟪e j, f i⟫_ℂ) (⟪f i, Z (e j)⟫_ℂ) (p j) hβ
  rw [norm_inner_symm (e j) (f i)] at h
  linarith [h, show p j ^ 2 * ‖⟪f i, e j⟫_ℂ‖ ^ 2 / (q i + t * p j) =
    ‖⟪f i, e j⟫_ℂ‖ ^ 2 * p j ^ 2 / (q i + t * p j) by ring]

/-- The resolvent sum is attained by the variational functional. -/
theorem exists_resolventFunctional_eq (hp : ∀ j, 0 < p j) (hq : ∀ i, 0 < q i) {t : ℝ}
    (ht : 0 < t) :
    ∃ Z : H →ₗ[ℂ] H, resolventFunctional t ρ σ Z =
      ∑ i, ∑ j, ‖⟪f i, e j⟫_ℂ‖ ^ 2 * p j ^ 2 / (q i + t * p j) := by
  classical
  set z : κ → ι → ℂ := fun i j => ((p j / (q i + t * p j) : ℝ) : ℂ) * ⟪f i, e j⟫_ℂ with hz
  set Z : H →ₗ[ℂ] H := ∑ i, ∑ j, z i j • (innerₛₗ ℂ (e j)).smulRight (f i) with hZdef
  have hZ : ∀ i j, ⟪f i, Z (e j)⟫_ℂ = z i j := by
    intro i j
    simp [hZdef, LinearMap.sum_apply, inner_sum, inner_smul_right, e.inner_eq_ite,
      f.inner_eq_ite]
  refine ⟨Z, ?_⟩
  rw [resolventFunctional_eq_sum e f hρ hσ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hβ : 0 < q i + t * p j := by have := hp j; have := hq i; positivity
  rw [hZ, hz, ← inner_conj_symm]
  exact two_mul_re_conj_mul_sub_eq _ _ hβ.ne'

end Variational

/-! ### The spectral formula for the relative entropy -/

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (e : OrthonormalBasis ι ℂ H) (f : OrthonormalBasis κ ℂ H)
  {ρ σ : H →L[ℂ] H} {p : ι → ℝ} {q : κ → ℝ}
  (hρ : ∀ j, ρ (e j) = (p j : ℂ) • e j) (hσ : ∀ i, σ (f i) = (q i : ℂ) • f i)
include hρ

/-- The diagonal of `ρ` in a second orthonormal basis, through the spectral data of `ρ`. -/
theorem re_inner_apply_eq_sum (i : κ) :
    RCLike.re ⟪f i, ρ (f i)⟫_ℂ = ∑ j, ‖⟪f i, e j⟫_ℂ‖ ^ 2 * p j := by
  have h : ρ (f i) = ∑ j, (⟪e j, f i⟫_ℂ * (p j : ℂ)) • e j := by
    conv_lhs => rw [← e.sum_repr' (f i)]
    simp only [map_sum, map_smul, hρ, smul_smul]
  rw [h, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, ← inner_conj_symm (e j) (f i), mul_right_comm, RCLike.conj_mul]
  simp [← Complex.ofReal_pow]

/-- `re Tr ρ = ∑ᵢ ∑ⱼ |⟨fᵢ, eⱼ⟩|² pⱼ`. -/
theorem re_trace_eq_sum : RCLike.re (LinearMap.trace ℂ H ρ.toLinearMap) =
    ∑ i, ∑ j, ‖⟪f i, e j⟫_ℂ‖ ^ 2 * p j := by
  rw [Finset.sum_comm, LinearMap.trace_eq_sum_inner _ e, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, sum_norm_inner_sq_eq_one e f, one_mul, coe_coe, hρ, inner_smul_right,
    inner_self_eq_norm_sq_to_K, e.norm_eq_one]
  simp

include hσ in
/-- **Spectral formula for the relative entropy**:
`D(ρ‖σ) = ∑ᵢ ∑ⱼ |⟨fᵢ, eⱼ⟩|² pⱼ (log pⱼ - log qᵢ)` (Nielsen & Chuang, proof of Theorem 11.7). -/
theorem quantumRelativeEntropy_eq_sum [FiniteDimensional ℂ H] [CompleteSpace H] :
    quantumRelativeEntropy ρ σ =
      ∑ i, ∑ j, ‖⟪f i, e j⟫_ℂ‖ ^ 2 * p j * (Real.log (p j) - Real.log (q i)) := by
  have hd : ∀ j, RCLike.re ⟪e j, ρ (e j)⟫_ℂ = p j := by
    intro j
    rw [hρ, inner_smul_right, inner_self_eq_norm_sq_to_K, e.norm_eq_one]
    simp
  rw [quantumRelativeEntropy_def, re_trace_cfc_comp e hρ, re_trace_cfc_comp f hσ]
  simp only [hd, re_inner_apply_eq_sum e f hρ, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_norm_inner_sq_eq_one e f]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end Spectral

/-! ### Comparison of relative entropies through the variational functional -/

section Comparison

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- An eigenvalue of an operator with positive definite quadratic form is positive. -/
theorem eigenvalue_pos {ι : Type*} [Fintype ι] {A : H →L[ℂ] H} (b : OrthonormalBasis ι ℂ H)
    {μ : ι → ℝ} (hb : ∀ i, A (b i) = (μ i : ℂ) • b i)
    (hA : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, A x⟫_ℂ) (i : ι) : 0 < μ i := by
  have h := hA (b i) (b.orthonormal.ne_zero i)
  rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one] at h
  simpa using h

/-- **Comparison principle.** If the variational functional of `(ρ', σ')` is dominated pointwise by
that of `(ρ, σ)` (every `Z` has a `W` with the same value) and the traces of `ρ'` and `ρ` agree,
then `D(ρ'‖σ') ≤ D(ρ‖σ)`, for self-adjoint operators with positive definite quadratic forms. -/
theorem quantumRelativeEntropy_le_of_resolventFunctional
    {ρ σ : K →L[ℂ] K} {ρ' σ' : H →L[ℂ] H}
    (hρ : IsSelfAdjoint ρ) (hσ : IsSelfAdjoint σ) (hρ' : IsSelfAdjoint ρ')
    (hσ' : IsSelfAdjoint σ')
    (pρ : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, ρ x⟫_ℂ) (pσ : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, σ x⟫_ℂ)
    (pρ' : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, ρ' x⟫_ℂ)
    (pσ' : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, σ' x⟫_ℂ)
    (hmass : RCLike.re (LinearMap.trace ℂ H ρ'.toLinearMap) =
      RCLike.re (LinearMap.trace ℂ K ρ.toLinearMap))
    (hF : ∀ t : ℝ, 0 < t → ∀ Z : H →ₗ[ℂ] H, ∃ W : K →ₗ[ℂ] K,
      resolventFunctional t ρ' σ' Z = resolventFunctional t ρ σ W) :
    quantumRelativeEntropy ρ' σ' ≤ quantumRelativeEntropy ρ σ := by
  obtain ⟨e, p, he⟩ := exists_eigenbasis hρ
  obtain ⟨f, q, hf⟩ := exists_eigenbasis hσ
  obtain ⟨e', p', he'⟩ := exists_eigenbasis hρ'
  obtain ⟨f', q', hf'⟩ := exists_eigenbasis hσ'
  have hp := eigenvalue_pos e he pρ
  have hq := eigenvalue_pos f hf pσ
  have hp' := eigenvalue_pos e' he' pρ'
  have hq' := eigenvalue_pos f' hf' pσ'
  rw [quantumRelativeEntropy_eq_sum e f he hf, quantumRelativeEntropy_eq_sum e' f' he' hf']
  have key := sum_mul_log_sub_le_of_resolvent
    (α := Fin (finrank ℂ K) × Fin (finrank ℂ K)) (β := Fin (finrank ℂ H) × Fin (finrank ℂ H))
    (c := fun a => ‖⟪f a.1, e a.2⟫_ℂ‖ ^ 2) (p := fun a => p a.2) (q := fun a => q a.1)
    (c' := fun a => ‖⟪f' a.1, e' a.2⟫_ℂ‖ ^ 2) (p' := fun a => p' a.2) (q' := fun a => q' a.1)
    (fun _ => by positivity) (fun a => hp a.2) (fun a => hq a.1)
    (fun _ => by positivity) (fun a => hp' a.2) (fun a => hq' a.1) ?_ ?_
  · simpa only [Fintype.sum_prod_type] using key
  · simp only [Fintype.sum_prod_type]
    rw [← re_trace_eq_sum e f he, ← re_trace_eq_sum e' f' he', hmass]
  · intro t ht
    simp only [Fintype.sum_prod_type]
    obtain ⟨Z, hZ⟩ := exists_resolventFunctional_eq e' f' he' hf' hp' hq' ht
    obtain ⟨W, hW⟩ := hF t ht Z
    rw [← hZ, hW]
    exact resolventFunctional_le e f he hf hp hq ht W

end Comparison

/-! ### The partial trace and the variational functional -/

section PartialTrace

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- `Tr_F ((A ⊗ 1) T) = A Tr_F T`. -/
theorem partialTraceRight_map_id_comp (b : OrthonormalBasis ι ℂ F) (A : E →ₗ[ℂ] E)
    (T : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) :
    LinearMap.partialTraceRight b (TensorProduct.map A LinearMap.id ∘ₗ T) =
      A ∘ₗ LinearMap.partialTraceRight b T := by
  ext x
  simp only [LinearMap.partialTraceRight_apply_rid, LinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize T (x ⊗ₜ b j) = y
  induction y using TensorProduct.inductionOn with
  | tmul u v => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- `Tr ((A ⊗ 1) T) = Tr (A Tr_F T)`. -/
theorem trace_map_id_comp (b : OrthonormalBasis ι ℂ F) (A : E →ₗ[ℂ] E)
    (T : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) :
    LinearMap.trace ℂ (E ⊗[ℂ] F) (TensorProduct.map A LinearMap.id ∘ₗ T) =
      LinearMap.trace ℂ E (A ∘ₗ LinearMap.partialTraceRight b T) := by
  rw [← LinearMap.trace_partialTraceRight b, partialTraceRight_map_id_comp]

/-- The variational functional of `(ρ, σ)` at `Z ⊗ 1` is that of `(Tr_F ρ, Tr_F σ)` at `Z`. -/
theorem resolventFunctional_map_id (b : OrthonormalBasis ι ℂ F) (t : ℝ)
    (ρ σ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) (Z : E →ₗ[ℂ] E) :
    resolventFunctional t ρ σ (TensorProduct.map Z LinearMap.id) =
      resolventFunctional t (LinearMap.partialTraceRight b ρ)
        (LinearMap.partialTraceRight b σ) Z := by
  have hadj : LinearMap.adjoint (TensorProduct.map Z (LinearMap.id : F →ₗ[ℂ] F)) =
      TensorProduct.map (LinearMap.adjoint Z) LinearMap.id := by
    rw [TensorProduct.adjoint_map, LinearMap.adjoint_id]
  simp only [resolventFunctional, hadj, ← TensorProduct.map_comp, LinearMap.id_comp,
    trace_map_id_comp b]

end PartialTrace

/-! ### Shifts and marginals -/

section Shift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A positive operator shifted by `c • 1`, `c > 0`, has a positive definite quadratic form. -/
theorem re_inner_add_smul_one_pos {A : H →L[ℂ] H} (hA : A.IsPositive) {c : ℝ} (hc : 0 < c)
    (x : H) (hx : x ≠ 0) : 0 < RCLike.re ⟪x, (A + (c : ℂ) • 1) x⟫_ℂ := by
  have h3 : RCLike.re ((c : ℂ) * ⟪x, x⟫_ℂ) = c * ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [add_apply, inner_add_right, map_add, smul_apply, one_apply_eq_self, inner_smul_right, h3]
  have h1 := hA.re_inner_nonneg_right x
  have h2 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  positivity

end Shift

section Marginal

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Tracing out `F` sends the shift `c • 1` to `(d c) • 1`, `d = dim F`. -/
theorem partialTraceRight_add_smul_one (b : OrthonormalBasis ι ℂ F)
    (X : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) (c : ℝ) :
    LinearMap.toContinuousLinearMap (LinearMap.partialTraceRight b
        ((X + (c : ℂ) • 1 : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)) =
      LinearMap.toContinuousLinearMap
          (LinearMap.partialTraceRight b (X : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)) +
        ((finrank ℂ F * c : ℝ) : ℂ) • 1 := by
  have h1 : ((X + (c : ℂ) • 1 : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) =
      (X : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) + (c : ℂ) • TensorProduct.map LinearMap.id LinearMap.id := by
    rw [TensorProduct.map_id]
    rfl
  have hLM : ∀ T : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F,
      LinearMap.partialTraceRight b T = LinearMap.partialTraceRightLM b T := fun _ => rfl
  rw [h1, hLM ((X : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) +
      (c : ℂ) • TensorProduct.map LinearMap.id LinearMap.id), map_add, map_smul, ← hLM, ← hLM,
    LinearMap.partialTraceRight_map, LinearMap.trace_id]
  ext x
  simp [smul_smul, mul_comm]

/-- The support condition passes to the `E`-marginals: if `σ (x ⊗ bⱼ) = 0` is forced by
`Tr_F σ x = 0` (positivity of `σ`), then `ρ (x ⊗ bⱼ) = 0` and so `Tr_F ρ x = 0`. -/
theorem hasSupportLE_partialTraceRight (b : OrthonormalBasis ι ℂ F)
    {ρ σ : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F} (hσ : σ.IsPositive) (h : ρ.HasSupportLE σ) :
    (LinearMap.toContinuousLinearMap
        (LinearMap.partialTraceRight b (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))).HasSupportLE
      (LinearMap.toContinuousLinearMap
        (LinearMap.partialTraceRight b (σ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))) := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.coe_toContinuousLinearMap] at hx ⊢
  have hz : ∀ j, σ (x ⊗ₜ[ℂ] b j) = 0 := by
    have hsum : ⟪x, LinearMap.partialTraceRight b (σ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) x⟫_ℂ =
        ∑ j, ⟪x ⊗ₜ[ℂ] b j, σ (x ⊗ₜ[ℂ] b j)⟫_ℂ := by
      rw [LinearMap.partialTraceRight_eq_sum_adjoint]
      simp only [LinearMap.sum_apply, inner_sum, LinearMap.comp_apply,
        LinearMap.adjoint_inner_right, LinearMap.flip_apply, TensorProduct.mk_apply, coe_coe]
    rw [hx, inner_zero_right] at hsum
    have hre := congrArg RCLike.re hsum
    rw [map_zero, map_sum] at hre
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hσ.re_inner_nonneg_right (x ⊗ₜ[ℂ] b j))).mp hre.symm j (Finset.mem_univ j)
    exact apply_eq_zero_of_re_inner_self_eq_zero (nonneg_iff_isPositive.mpr hσ) hj
  rw [LinearMap.partialTraceRight_apply_rid]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hρj : (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) (x ⊗ₜ[ℂ] b j) = 0 := h (hz j)
  rw [hρj, map_zero, map_zero]

end Marginal

section Core

variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Monotonicity under the right partial trace, positive definite case.** -/
theorem quantumRelativeEntropy_partialTraceRight_le_of_posDef (b : OrthonormalBasis ι ℂ F)
    {ρ σ : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F} (hρ : IsSelfAdjoint ρ) (hσ : IsSelfAdjoint σ)
    (hρE : IsSelfAdjoint (LinearMap.toContinuousLinearMap
      (LinearMap.partialTraceRight b (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))))
    (hσE : IsSelfAdjoint (LinearMap.toContinuousLinearMap
      (LinearMap.partialTraceRight b (σ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))))
    (pρ : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, ρ x⟫_ℂ) (pσ : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, σ x⟫_ℂ)
    (pρE : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, LinearMap.toContinuousLinearMap
      (LinearMap.partialTraceRight b (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)) x⟫_ℂ)
    (pσE : ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, LinearMap.toContinuousLinearMap
      (LinearMap.partialTraceRight b (σ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)) x⟫_ℂ) :
    (LinearMap.toContinuousLinearMap
          (LinearMap.partialTraceRight b (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))).quantumRelativeEntropy
        (LinearMap.toContinuousLinearMap
          (LinearMap.partialTraceRight b (σ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)))
      ≤ ρ.quantumRelativeEntropy σ :=
  quantumRelativeEntropy_le_of_resolventFunctional hρ hσ hρE hσE pρ pσ pρE pσE
    (by rw [LinearMap.coe_toContinuousLinearMap, LinearMap.trace_partialTraceRight])
    (fun t _ Z => ⟨TensorProduct.map Z LinearMap.id, by
      rw [resolventFunctional_map_id b]
      simp only [LinearMap.coe_toContinuousLinearMap]⟩)

end Core

end R50Aux

variable {ι E F : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]

end ContinuousLinearMap
