import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.Fidelity
import QITFoundation.R50.QA.Postulates.StateSpace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import AxQM.Postulates.API.PureState
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.Mathlib.Polar
import QITFoundation.Mathlib.TraceNormTensor
import AxQM.NC.Ch9.Theorem9_4

-- ctx7-exempt: QITFoundation is this repository's own library (API read from its source here).

/-!
# Uhlmann's theorem (Nielsen & Chuang, Theorem 9.4)

`F(ρ, σ) = max |⟨ψ|φ⟩|` over purifications `ψ` of `ρ` and `φ` of `σ` into `S ⊗ S`.

The proof is Nielsen & Chuang's proof of Theorem 9.4 (also Wilde, Theorem 9.2.1) in operator
language. Every vector of `S ⊗ S` is the vectorization `vec A = ∑ᵢ A bᵢ ⊗ bᵢ` of an operator `A`
(`b` the orthonormal basis in which the reduced state is computed), with
`Tr_2 |vec A⟩⟨vec A| = A A†` and `⟨vec A, vec B⟩ = Tr(A† B)`. A purification of `ρ` is therefore
`vec (√ρ U)` with `U` unitary (polar decomposition), the overlap is bounded by the trace norm
`‖√σ √ρ‖₁ = F(ρ, σ)` (N&C Lemma 9.5), and the bound is attained at the unitary of the polar
decomposition of `√σ √ρ`.
-/

open scoped InnerProductSpace TensorProduct
open ContinuousLinearMap

noncomputable section

namespace AxQM

namespace Uhlmann.R50Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {ι : Type*} [Fintype ι]

/-- The vectorization `A ↦ ∑ᵢ A bᵢ ⊗ bᵢ` of an operator in an orthonormal basis `b`. -/
def vecOp (b : OrthonormalBasis ι ℂ H) : (H →L[ℂ] H) →ₗ[ℂ] H ⊗[ℂ] H where
  toFun A := ∑ i, A (b i) ⊗ₜ[ℂ] b i
  map_add' A B := by
    simp only [add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [smul_apply, TensorProduct.smul_tmul', Finset.smul_sum, RingHom.id_apply]

omit [FiniteDimensional ℂ H] in
/-- `⟨y ⊗ bⱼ, vec A⟩ = ⟨y, A bⱼ⟩`. -/
theorem inner_tmul_vecOp (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) (y : H) (j : ι) :
    ⟪y ⊗ₜ[ℂ] b j, vecOp b A⟫_ℂ = ⟪y, A (b j)⟫_ℂ := by
  classical
  show ⟪y ⊗ₜ[ℂ] b j, ∑ i, A (b i) ⊗ₜ[ℂ] b i⟫_ℂ = _
  simp only [inner_sum, TensorProduct.inner_tmul, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `⟨vec A, vec B⟩ = Tr(A† B)`, the Hilbert–Schmidt inner product. -/
theorem inner_vecOp (b : OrthonormalBasis ι ℂ H) (A B : H →L[ℂ] H) :
    ⟪vecOp b A, vecOp b B⟫_ℂ = LinearMap.trace ℂ H ↑(star A * B) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  show ⟪∑ i, A (b i) ⊗ₜ[ℂ] b i, vecOp b B⟫_ℂ = _
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_tmul_vecOp, ContinuousLinearMap.coe_coe, mul_apply_eq_comp, star_eq_adjoint,
    adjoint_inner_right]

/-- `Tr_2 |vec A⟩⟨vec A| = A A†`. -/
theorem partialTraceRight_rankOne_vecOp (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    LinearMap.partialTraceRight b
      ((InnerProductSpace.rankOne ℂ (vecOp b A) (vecOp b A) : H ⊗[ℂ] H →L[ℂ] H ⊗[ℂ] H) :
        H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H) = ((A * star A : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [LinearMap.partialTraceRight_apply_rid]
  simp only [inner_sum]
  -- `rid ∘ (I ⊗ ⟨b i|)` is the adjoint of `y ↦ y ⊗ b i`
  have h1 : ∀ (i : ι) (w : H ⊗[ℂ] H),
      ⟪y, TensorProduct.rid ℂ H ((innerₛₗ ℂ (b i)).lTensor H w)⟫_ℂ = ⟪y ⊗ₜ[ℂ] b i, w⟫_ℂ :=
    fun i w => by
      have := congrArg (fun L => ⟪y, L w⟫_ℂ)
        (LinearMap.adjoint_flip_mk (𝕜 := ℂ) (E := H) (b i)).symm
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.adjoint_inner_right,
        LinearMap.flip_apply, TensorProduct.mk_apply] using this
  have h2 : ∀ i, ⟪vecOp b A, x ⊗ₜ[ℂ] b i⟫_ℂ = ⟪A (b i), x⟫_ℂ := fun i => by
    rw [← inner_conj_symm (vecOp b A), inner_tmul_vecOp, inner_conj_symm]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, map_smul,
    inner_smul_right, h1, h2, inner_tmul_vecOp]
  rw [mul_apply_eq_comp, star_eq_adjoint, ← adjoint_inner_left, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjoint_inner_left, adjoint_inner_right, mul_comm]

/-- Every vector of `H ⊗ H` is a vectorization: `vec` is injective between spaces of equal
dimension. -/
theorem vecOp_surjective (b : OrthonormalBasis ι ℂ H) : Function.Surjective (vecOp b) := by
  have hinj : Function.Injective (vecOp b) := by
    refine (injective_iff_map_eq_zero (vecOp b)).mpr fun A hA => ?_
    have hj : ∀ j, A (b j) = 0 := fun j => by
      refine ext_inner_left ℂ fun y => ?_
      rw [← inner_tmul_vecOp, hA, inner_zero_right, inner_zero_right]
    refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun j => ?_)
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, hj,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply]
  have hdim : Module.finrank ℂ (H →L[ℂ] H) = Module.finrank ℂ (H ⊗[ℂ] H) := by
    rw [← (LinearMap.toContinuousLinearMap : (H →ₗ[ℂ] H) ≃ₗ[ℂ] (H →L[ℂ] H)).finrank_eq,
      Module.finrank_linearMap, Module.finrank_tensorProduct]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj

/-- The vectorization of an operator with `Tr(A A†) = 1` is a unit vector. -/
theorem norm_vecOp_eq_one (b : OrthonormalBasis ι ℂ H) {A : H →L[ℂ] H}
    (hA : LinearMap.trace ℂ H ↑(A * star A) = 1) : ‖vecOp b A‖ = 1 := by
  have h : ⟪vecOp b A, vecOp b A⟫_ℂ = 1 := by
    rw [inner_vecOp, ContinuousLinearMap.toLinearMap_mul, LinearMap.trace_mul_comm,
      ← ContinuousLinearMap.toLinearMap_mul, hA]
  have h2 : ‖vecOp b A‖ ^ 2 = 1 :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (vecOp b A)).symm.trans
      ((congrArg RCLike.re h).trans RCLike.one_re)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

/-- If `A A† = P` then `A = √P U` for a unitary `U`: the polar decomposition of `A†`
(N&C Theorem 2.3), whose absolute value is `√(A A†)`. -/
theorem exists_mem_unitary_eq_sqrt_mul {A P : H →L[ℂ] H} (h : A * star A = P) :
    ∃ U ∈ unitary (H →L[ℂ] H), A = CFC.sqrt P * U := by
  obtain ⟨V, hV, hAV⟩ := exists_mem_unitary_eq_mul_absoluteValue (star A)
  rw [absoluteValue_eq_abs, CFC.abs, star_star, h] at hAV
  refine ⟨star V, Unitary.star_mem hV, ?_⟩
  have := congrArg star hAV
  rwa [star_star, star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq] at this

end Uhlmann.R50Aux

open Uhlmann.R50Aux

variable {S : QSystem}

namespace Uhlmann.R50Aux

/-- The fidelity is the trace norm `F(ρ, σ) = ‖√σ √ρ‖₁` (N&C eq. (9.53), as used in the proof of
Theorem 9.4). -/
theorem fidelity_eq_traceNorm_sqrt_mul_sqrt (ρ σ : State S) :
    ρ.fidelity σ = (CFC.sqrt σ.op * CFC.sqrt ρ.op).traceNorm := by
  have hs (a : S.space →L[ℂ] S.space) (ha : 0 ≤ a) : cfc Real.sqrt a = CFC.sqrt a := by
    rw [CFC.sqrt_eq_real_sqrt a ha, cfcₙ_eq_cfc]
  have hρ : 0 ≤ ρ.op := nonneg_iff_isPositive.mpr ρ.isPositive_op
  have hσ : 0 ≤ σ.op := nonneg_iff_isPositive.mpr σ.isPositive_op
  have hsa : star (CFC.sqrt ρ.op) = CFC.sqrt ρ.op :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hsb : star (CFC.sqrt σ.op) = CFC.sqrt σ.op :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have key : star (CFC.sqrt σ.op * CFC.sqrt ρ.op) * (CFC.sqrt σ.op * CFC.sqrt ρ.op) =
      CFC.sqrt ρ.op * σ.op * CFC.sqrt ρ.op := by
    rw [star_mul, hsa, hsb, show CFC.sqrt ρ.op * CFC.sqrt σ.op * (CFC.sqrt σ.op * CFC.sqrt ρ.op) =
      CFC.sqrt ρ.op * (CFC.sqrt σ.op * CFC.sqrt σ.op) * CFC.sqrt ρ.op by simp only [mul_assoc],
      CFC.sqrt_mul_sqrt_self σ.op hσ]
  have hnn : 0 ≤ CFC.sqrt ρ.op * σ.op * CFC.sqrt ρ.op := by
    rw [← key]
    exact star_mul_self_nonneg _
  rw [traceNorm_eq_re_trace_abs, CFC.abs, key, State.fidelity, hs ρ.op hρ, hs _ hnn]

/-- A pure state of `S ⊗ S` whose vector is `vec A` has left marginal `A A†`. -/
theorem reducedLeft_op_of_vec_eq (ψ : PureState (S ⊗ S)) (A : S.space →L[ℂ] S.space)
    (h : ψ.vec = vecOp (stdOrthonormalBasis ℂ S.space) A) :
    ψ.toState.reducedLeft.op = A * star A := by
  obtain ⟨v, hv⟩ := ψ
  change v = _ at h
  subst h
  change (LinearMap.partialTraceRight (stdOrthonormalBasis ℂ S.space)
    ((InnerProductSpace.rankOne ℂ (vecOp (stdOrthonormalBasis ℂ S.space) A)
      (vecOp (stdOrthonormalBasis ℂ S.space) A) : _ →L[ℂ] _) :
        S.space ⊗[ℂ] S.space →ₗ[ℂ] S.space ⊗[ℂ] S.space)).toContinuousLinearMap = A * star A
  rw [partialTraceRight_rankOne_vecOp]
  rfl

end Uhlmann.R50Aux

end AxQM
