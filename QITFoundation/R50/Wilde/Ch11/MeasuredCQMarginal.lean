/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Ported from the Wilde formalization `Wilde/Ch11/MeasuredCQMarginal.lean` (Apache-2.0, ours) onto the QITFoundation
postulate layer and upstream Mathlib.
-/
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ToMathlib.Analysis.InnerProductSpace.PostMeasurement
import QITFoundation.Mathlib.PostMeasurement
import ToMathlib.Analysis.InnerProductSpace.RankOneProjector
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import AxQM.Postulates.API.CompositeMeasurement
import QITFoundation.Postulates.Measurement
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.QA.Postulates.Measurement
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.R50.Wilde.Ch11.Exercise11_9_8
import QITFoundation.R50.Wilde.Core.LeftDilation
import QITFoundation.R50.Wilde.Core.PartialTraceCyclic
import QITFoundation.R50.Wilde.Core.TensorChannelExt

/-!
# The measured cq state: flagged-mixture entropy and its `B`-marginal

Wilde, *Quantum Information Theory* (2nd ed.), Theorem 11.9.5 (uncertainty principle with quantum
memory): the post-measurement cq state `σ_XB = ∑ₓ |x⟩⟨x| ⊗ Tr_A[(Λ^x ⊗ I) ρ_AB]`
(`Wilde.Ch11.measuredCQ`).

## Main results

* `vonNeumannEntropy_mix_quditBasis_tmul` — `H(∑ₖ pₖ |k⟩⟨k| ⊗ τₖ) = H(p) + ∑ₖ pₖ H(τₖ)` (the joint-entropy
  theorem, Nielsen & Chuang Theorem 11.10 (4), with the classical flag on the LEFT);
* `bornProb_smul_post_reducedRight_op` — the Born weight times the post-measurement marginal is the marginal
  of the unnormalised post-measurement operator;
* `measuredCQ_reducedRight` — `Tr_X[σ_{XB}] = ρ_B` (cyclicity on the traced factor + completeness).

## Helpers

* `Wilde.Ch11.R50Aux.postOp_onLeft_toLinearMap`: the unnormalised post-measurement operator of the
  ampliated measurement `{Mₓ ⊗ 1}` is `(Mₓ ⊗ 1) ρ (Mₓ ⊗ 1)†` (definitional).
* `Wilde.Ch11.R50Aux.sum_partialTraceLeft_conj_tensorMap_id`: `∑ᵢ Tr_E[(Mᵢ ⊗ 1) R (Mᵢ ⊗ 1)†] = Tr_E[R]`
  under completeness, stated on a bare `E ⊗[ℂ] F`. The source proved this inline on `A ⊗ B`; there the
  rewrites are blocked because `(A ⊗ B).space` carries the `QSystem` instances, which are only
  definitionally equal to the `TensorProduct` ones, so the step is factored out and applied by `exact`.
-/

open AxQM ContinuousLinearMap InnerProductSpace
open scoped TensorProduct InnerProductSpace


namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- `(∑ₖ Sₖ ⊗ 1) ∘ ρ = ∑ₖ (Sₖ ⊗ 1) ∘ ρ`. -/
theorem tensorMap_sum_id_comp {κ : Type*} [Fintype κ] (S : κ → E →ₗ[𝕜] E)
    (ρ : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    TensorProduct.map (∑ k, S k) (LinearMap.id : F →ₗ[𝕜] F) ∘ₗ ρ
      = ∑ k, TensorProduct.map (S k) LinearMap.id ∘ₗ ρ := by
  have hmap : TensorProduct.map (∑ k, S k) (LinearMap.id : F →ₗ[𝕜] F)
      = ∑ k, TensorProduct.map (S k) LinearMap.id := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp [TensorProduct.sum_tmul]
  rw [hmap]
  refine LinearMap.ext fun v ↦ ?_
  simp [LinearMap.sum_apply]

end LinearMap

namespace Wilde.Ch11

variable {A B : QSystem} {r : ℕ}

namespace R50Aux

/-- The unnormalised post-measurement operator of the ampliated measurement `{Mₓ ⊗ 1_B}`
(`Measurement.onLeft`) is `(Mₓ ⊗ 1) ρ (Mₓ ⊗ 1)†` (Nielsen & Chuang §2.2.8, §2.4.1; Wilde
eq. (4.94) numerator). -/
theorem postOp_onLeft_toLinearMap (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) (x : Fin r) :
    ((ContinuousLinearMap.postOp (m.onLeft B).op ρ.op x).toLinearMap
        : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space)
      = ((TensorProduct.mapL (m.op x) (1 : B.space →L[ℂ] B.space) ∘L ρ.op
          ∘L adjoint (TensorProduct.mapL (m.op x) (1 : B.space →L[ℂ] B.space))
            : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space)
          : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space) :=
  rfl

section Generic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Tracing out the measured factor undoes the measurement**: if `∑ᵢ Mᵢ† Mᵢ = 1` then
`∑ᵢ Tr_E[(Mᵢ ⊗ 1) R (Mᵢ ⊗ 1)†] = Tr_E[R]` (cyclicity of the partial trace on the traced factor,
then completeness; Nielsen & Chuang §2.4.3, Wilde Theorem 11.9.5). -/
theorem sum_partialTraceLeft_conj_tensorMap_id {ι ι₁ : Type*} [Fintype ι] [Fintype ι₁]
    (b : OrthonormalBasis ι₁ ℂ E) (M : ι → E →L[ℂ] E) (hM : ∑ i, adjoint (M i) ∘L M i = 1)
    (R : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) :
    ∑ i, LinearMap.partialTraceLeft b
        ((TensorProduct.mapL (M i) (1 : F →L[ℂ] F) ∘L R
            ∘L adjoint (TensorProduct.mapL (M i) (1 : F →L[ℂ] F)) : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F)
          : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)
      = LinearMap.partialTraceLeft b (R : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) := by
  have hx : ∀ i, LinearMap.partialTraceLeft b
      ((TensorProduct.mapL (M i) (1 : F →L[ℂ] F) ∘L R
          ∘L adjoint (TensorProduct.mapL (M i) (1 : F →L[ℂ] F)) : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F)
        : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)
      = LinearMap.partialTraceLeft b
          (TensorProduct.map ((adjoint (M i) ∘L M i : E →L[ℂ] E) : E →ₗ[ℂ] E) LinearMap.id
            ∘ₗ (R : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)) := by
    intro i
    rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      ← ContinuousLinearMap.adjoint_toLinearMap, TensorProduct.mapL_toLinearMap,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, LinearMap.adjoint_tensorMap,
      LinearMap.adjoint_id, ← LinearMap.comp_assoc, LinearMap.partialTraceLeft_comp_tensorMap_id_left,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp,
      ContinuousLinearMap.adjoint_toLinearMap, ← ContinuousLinearMap.toLinearMap_comp]
  simp_rw [hx, ← LinearMap.partialTraceLeftLM_apply]
  rw [← map_sum, ← LinearMap.tensorMap_sum_id_comp, ← ContinuousLinearMap.toLinearMap_sum, hM,
    ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, TensorProduct.map_id,
    LinearMap.id_comp]

end Generic

end R50Aux

/-- **Entropy of a register-flagged mixture** `∑ₖ pₖ |k⟩⟨k| ⊗ τₖ`: `H(p) + ∑ₖ pₖ H(τₖ)`
(the joint-entropy theorem with the classical flag on the LEFT). -/
theorem vonNeumannEntropy_mix_quditBasis_tmul (p : Fin r → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) (τ : Fin r → State B) :
    (State.mix p hp hsum fun k => (quditBasis k).toState.tmul (τ k)).vonNeumannEntropy
      = Real.entropy p + ∑ k, p k * (τ k).vonNeumannEntropy := by
  rw [State.vonNeumannEntropy_mix_eq_of_pairwise_op_mul_eq_zero]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [State.vonNeumannEntropy_tmul, PureState.vonNeumannEntropy_toState_eq_zero, zero_add]
  · intro i j hij
    rw [State.tmul_op, State.tmul_op]
    erw [← TensorProduct.mapL_mul]
    have h0 : (quditBasis i).toState.op * (quditBasis j).toState.op = 0 :=
      InnerProductSpace.rankOne_self_mul_rankOne_self_eq_zero_of_orthonormal
        (quditBasis_orthonormal r) hij
    rw [h0, TensorProduct.mapL_zero_left]
    rfl

set_option synthInstance.maxHeartbeats 50000 in
/-- The Born weight times the post-measurement `B`-marginal is the `B`-marginal of the unnormalised
post-measurement operator (also when the outcome has probability zero). -/
theorem bornProb_smul_post_reducedRight_op (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) (x : Fin r) :
    ((m.onLeft B).bornProb ρ x : ℂ) • (if h : (m.onLeft B).bornProb ρ x ≠ 0
        then ((m.onLeft B).postMeasurement ρ x h).reducedRight else ρ.reducedRight).op
      = LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space)
          ((ContinuousLinearMap.postOp (m.onLeft B).op ρ.op x).toLinearMap
            : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space)) := by
  by_cases h : (m.onLeft B).bornProb ρ x ≠ 0
  · -- `postState` normalises by the complex trace `Tr{N† N ρ}`, which is the Born weight.
    have htr : LinearMap.trace ℂ (A ⊗ B).space
        ((adjoint ((m.onLeft B).op x) ∘L (m.onLeft B).op x ∘L ρ.op : (A ⊗ B) →L[ℂ] (A ⊗ B))
          : (A ⊗ B).space →ₗ[ℂ] (A ⊗ B).space) = ((m.onLeft B).bornProb ρ x : ℂ) := by
      rw [← ContinuousLinearMap.trace_postOp,
        ContinuousLinearMap.trace_postOp_eq_ofReal_re _ ρ.isDensity.isPositive,
        ← Measurement.bornProb_eq_re_trace_postOp]
    rw [dite_eq_left h, State.reducedRight_op, Measurement.postMeasurement_op,
      ContinuousLinearMap.postState, ContinuousLinearMap.toLinearMap_smul]
    erw [LinearMap.partialTraceLeft_smul, map_smul, smul_smul]
    rw [← Measurement.bornProb_eq_re_trace_postOp, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),
      one_smul]
  · rw [dite_eq_right h]
    have hp : (m.onLeft B).bornProb ρ x = 0 := not_not.mp h
    have htr := Measurement.bornProb_eq_re_trace_postOp (m.onLeft B) ρ x
    rw [hp] at htr
    have hT0 : ContinuousLinearMap.postOp (m.onLeft B).op ρ.op x = 0 :=
      Wilde.Core.ContinuousLinearMap.IsPositive.eq_zero_of_re_trace_eq_zero'
        (ContinuousLinearMap.postOp_isPositive _ ρ.isDensity.isPositive x) htr.symm
    have h0 : LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space)
        (0 : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space) = 0 :=
      map_zero (LinearMap.partialTraceLeftLM (stdOrthonormalBasis ℂ A.space))
    rw [hT0, ContinuousLinearMap.toLinearMap_zero]
    erw [h0]
    rw [map_zero, hp, Complex.ofReal_zero, zero_smul]

/-- **The `B`-marginal of the measured cq state is the `B`-marginal of the input**
(`Tr_X[σ_{XB}] = ρ_B`): cyclicity of the partial trace on the traced factor and completeness. -/
theorem measuredCQ_reducedRight (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    (measuredCQ m ρ).reducedRight = ρ.reducedRight := by
  refine State.ext ?_
  rw [measuredCQ, State.reducedRight_mix, State.mix_op]
  simp_rw [State.reducedRight_tmul]
  simp_rw [bornProb_smul_post_reducedRight_op, R50Aux.postOp_onLeft_toLinearMap]
  rw [State.reducedRight_op, ← map_sum]
  congr 1
  exact R50Aux.sum_partialTraceLeft_conj_tensorMap_id (F := B.space) _ m.op m.complete ρ.op

end Wilde.Ch11
