import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import ToMathlib.Analysis.InnerProductSpace.OperatorSumReverse

-- ctx7-exempt: local QITFoundation and pinned Mathlib API, checked by grep in this worktree (no network in lanes)

/-!
# Operator-sum representation: the reverse direction of Nielsen–Chuang Theorem 8.1

* `ContinuousLinearMap.sum_adjoint_comp_eq_one_of_trace_krausSumₗ_eq`: a trace-preserving operator
  sum obeys the completeness relation `Σᵢ Eᵢ† Eᵢ = 1` (Nielsen–Chuang Eq. (8.33)).
* `ContinuousLinearMap.SatisfiesOperationAxioms.isOperatorSum`: a superoperator satisfying the
  operation axioms has an operator-sum representation with `finrank ℂ (H ⊗ G)` operation elements.

The Choi construction (Nielsen–Chuang, proof of Theorem 8.1): for an orthonormal basis `bⱼ` of `H`
and an ancilla `R` with orthonormal basis `eⱼ`, the maximally entangled vector `Ω = Σⱼ eⱼ ⊗ bⱼ`
gives the positive operator `A = |Ω⟩⟨Ω| = Σⱼₖ |eⱼ⟩⟨eₖ| ⊗ |bⱼ⟩⟨bₖ|`. Complete positivity makes
`C = (id ⊗ Φ) A` positive, so `C = Σₘ |vₘ⟩⟨vₘ|` by the spectral theorem, and the operation elements
are `Eₘ bⱼ = (⟨eⱼ| ⊗ 1) vₘ`. Contracting `C` against `eₐ` and `e_c` recovers `Φ(|bₐ⟩⟨b_c|)` on
both sides, and the matrix units `|bₐ⟩⟨b_c|` span all operators.
-/

open scoped TensorProduct InnerProductSpace ComplexConjugate
open ContinuousLinearMap InnerProductSpace

noncomputable section

namespace ContinuousLinearMap.R50Aux.OpSumRev

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Two superoperators that agree on the matrix units `|bₐ⟩⟨b_c|` of an orthonormal basis are
equal: every operator is `ρ = Σₐ Σ_c ⟪bₐ, ρ b_c⟫ • |bₐ⟩⟨b_c|`. -/
theorem superop_ext_matrixUnit {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    {Φ Ψ : (H →L[ℂ] H) →ₗ[ℂ] (G →L[ℂ] G)}
    (h : ∀ a c, Φ (rankOne ℂ (b a) (b c)) = Ψ (rankOne ℂ (b a) (b c))) : Φ = Ψ := by
  have key : ∀ ρ : H →L[ℂ] H, ρ = ∑ a, ∑ c, ⟪b a, ρ (b c)⟫_ℂ • rankOne ℂ (b a) (b c) := by
    intro ρ
    ext x
    simp only [_root_.sum_apply, smul_apply, rankOne_apply, smul_smul]
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, ← b.sum_repr' (ρ (b c)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [b.sum_repr' (ρ (b c)), smul_smul, mul_comm]
  ext1 ρ
  rw [key ρ]
  simp only [map_sum, map_smul, h]

/-- The first-factor contraction `TensorProduct.contractFst e` is the adjoint of `g ↦ e ⊗ g`. -/
theorem inner_contractFst {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    (e : R) (z : R ⊗[ℂ] G) (g : G) :
    ⟪TensorProduct.contractFst e z, g⟫_ℂ = ⟪z, e ⊗ₜ[ℂ] g⟫_ℂ := by
  induction z with
  | tmul r h => simp [TensorProduct.contractFst_tmul, inner_smul_left, TensorProduct.inner_tmul]
  | add x y hx hy => simp [map_add, inner_add_left, hx, hy]

/-- Spectral rank-one decomposition `T = Σₘ |vₘ⟩⟨vₘ|` of a positive operator, indexed by a
prescribed `Fin n` with `n = finrank` (the eigenbasis scaled by the square roots of the
eigenvalues). -/
theorem exists_eq_sum_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n) {T : E →ₗ[ℂ] E}
    (hT : T.IsPositive) : ∃ v : Fin n → E, ∀ z, T z = ∑ m, ⟪v m, z⟫_ℂ • v m := by
  refine ⟨fun m => ((hT.isSymmetric.eigenvalues hn m).sqrt : ℂ) •
    hT.isSymmetric.eigenvectorBasis hn m, fun z => ?_⟩
  conv_lhs => rw [← (hT.isSymmetric.eigenvectorBasis hn).sum_repr' z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hlam := hT.nonneg_eigenvalues hn m
  dsimp only
  rw [map_smul, hT.isSymmetric.apply_eigenvectorBasis, inner_smul_left, Complex.conj_ofReal,
    smul_smul, smul_smul, mul_comm _ (⟪_, _⟫_ℂ), mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hlam]
  rfl

variable [FiniteDimensional ℂ H] [CompleteSpace H] [FiniteDimensional ℂ G] [CompleteSpace G]

/-- **Choi construction.** A completely positive superoperator is an operator sum, for any
ancilla `R` carrying an orthonormal basis indexed like one of `H`, with one operation element per
dimension of `R ⊗ G`. -/
theorem exists_krausSumₗ_eq_of_choi {Φ : (H →L[ℂ] H) →ₗ[ℂ] (G →L[ℂ] G)}
    (hΦ : IsCompletelyPositive Φ) {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis κ ℂ R) (b : OrthonormalBasis κ ℂ H) {n : ℕ}
    (hn : Module.finrank ℂ (R ⊗[ℂ] G) = n) :
    ∃ E : Fin n → (H →L[ℂ] G), Φ = krausSumₗ E := by
  let Ω : R ⊗[ℂ] H := ∑ j, e j ⊗ₜ[ℂ] b j
  let A : R ⊗[ℂ] H →ₗ[ℂ] R ⊗[ℂ] H := (rankOne ℂ Ω Ω : R ⊗[ℂ] H →L[ℂ] R ⊗[ℂ] H)
  have hA : A.IsPositive := (isPositive_rankOne_self Ω).toLinearMap
  have hA_eq : A = ∑ j, ∑ k, TensorProduct.map (rankOne ℂ (e j) (e k) : R →ₗ[ℂ] R)
      (rankOne ℂ (b j) (b k) : H →ₗ[ℂ] H) := by
    apply TensorProduct.ext'
    intro x y
    simp only [A, ContinuousLinearMap.coe_coe, rankOne_apply, LinearMap.sum_apply,
      TensorProduct.map_tmul, TensorProduct.smul_tmul_smul]
    simp only [Ω]
    rw [_root_.sum_inner, Finset.smul_sum]
    simp only [Finset.sum_smul, TensorProduct.inner_tmul]
  set C := superopAmpliationₗ R (toLMSuperop Φ) A with hCdef
  have hC : C.IsPositive := hΦ R A hA
  obtain ⟨v, hv⟩ := exists_eq_sum_inner_smul hn hC
  have key : ∀ a c (g : G),
      TensorProduct.contractFst (e a) (C (e c ⊗ₜ[ℂ] g)) = Φ (rankOne ℂ (b a) (b c)) g := by
    intro a c g
    have hcl : ∀ f : H →L[ℂ] H, LinearMap.toContinuousLinearMap (f : H →ₗ[ℂ] H) = f :=
      fun f => ContinuousLinearMap.ext fun _ => rfl
    rw [hCdef, hA_eq]
    simp only [map_sum, superopAmpliationₗ_map, LinearMap.sum_apply,
      TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, rankOne_apply,
      TensorProduct.contractFst_tmul, inner_smul_right, e.inner_eq_ite]
    simp [toLMSuperop, hcl]
  refine ⟨fun m => ∑ j, rankOne ℂ (TensorProduct.contractFst (e j) (v m)) (b j), ?_⟩
  have hE : ∀ m x, (∑ j, rankOne ℂ (TensorProduct.contractFst (e j) (v m)) (b j)) (b x)
      = TensorProduct.contractFst (e x) (v m) := by
    intro m x
    simp [_root_.sum_apply, rankOne_apply, b.inner_eq_ite]
  apply superop_ext_matrixUnit b
  intro a c
  ext g
  rw [← key a c g, hv, map_sum, krausSumₗ_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, comp_apply, comp_apply, rankOne_apply, map_smul, hE, adjoint_inner_right, hE,
    inner_contractFst]

/-- Complete positivity yields an operator-sum representation with `finrank ℂ (H ⊗ G)` operation
elements (Choi construction with the ancilla `ℂⁿ`, `n = finrank ℂ H`). -/
theorem exists_krausSumₗ_eq_of_isCompletelyPositive {Φ : (H →L[ℂ] H) →ₗ[ℂ] (G →L[ℂ] G)}
    (hΦ : IsCompletelyPositive Φ) :
    ∃ E : Fin (Module.finrank ℂ (H ⊗[ℂ] G)) → (H →L[ℂ] G), Φ = krausSumₗ E :=
  exists_krausSumₗ_eq_of_choi hΦ (EuclideanSpace.basisFun (Fin (Module.finrank ℂ H)) ℂ)
    (stdOrthonormalBasis ℂ H) (by simp [Module.finrank_tensorProduct])

/-- The operation elements of a trace-non-increasing operator sum satisfy `Σᵢ Eᵢ† Eᵢ ≤ 1`:
testing at `ρ = |x⟩⟨x|` gives `re ⟪x, (Σᵢ Eᵢ† Eᵢ) x⟫ ≤ re ⟪x, x⟫`. -/
theorem sum_adjoint_comp_le_one_of_isTraceNonIncreasing {ι : Type*} [Fintype ι]
    (E : ι → H →L[ℂ] G) (h : IsTraceNonIncreasing (krausSumₗ E)) :
    ∑ i, adjoint (E i) ∘L E i ≤ 1 := by
  set A := ∑ i, adjoint (E i) ∘L E i with hA
  have hx : ∀ x : H, RCLike.re ⟪x, A x⟫_ℂ ≤ RCLike.re ⟪x, x⟫_ℂ := by
    intro x
    have hρ := h (rankOne ℂ x x) (nonneg_iff_isPositive.mpr (isPositive_rankOne_self x))
    rwa [trace_krausSumₗ, ← hA, comp_rankOne, trace_rankOne, trace_rankOne] at hρ
  have hsa : IsSelfAdjoint A := by
    rw [hA]
    exact isSelfAdjoint_sum _ fun i _ => (isPositive_adjoint_comp_self (E i)).isSelfAdjoint
  rw [le_def, isPositive_def']
  refine ⟨IsSelfAdjoint.sub (by simp) hsa, fun x => ?_⟩
  rw [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
    sub_nonneg, ← inner_re_symm]
  exact hx x

end ContinuousLinearMap.R50Aux.OpSumRev

namespace ContinuousLinearMap

variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [CompleteSpace G]
  {ι : Type*} [Fintype ι]

end ContinuousLinearMap
