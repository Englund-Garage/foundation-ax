/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ToMathlib.Analysis.InnerProductSpace.PostMeasurement
import QITFoundation.Mathlib.PostMeasurement
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.CompositeMeasurement
import QITFoundation.Postulates.Measurement
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.QA.Postulates.Measurement
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.R50.Wilde.Ch11.Exercise11_9_8
import QITFoundation.R50.Wilde.Core.MeasurementKraus
import QITFoundation.R50.Wilde.Core.TensorChannelExt

/-!
# `measuredCQ` is the Kraus sum of the measurement channel

The bridge between the state-level `Wilde.Ch11.measuredCQ` (a `State.mix` of post-measurement
marginals flagged by the register basis) and the operator-level Kraus family
`Wilde.Core.measKraus`: `(measuredCQ m ρ).op = krausSumₗ (measKraus e a m.op) ρ.op`. The Born weight
cancels the post-measurement normalisation, and a zero-probability outcome contributes `0` on both
sides (`eq_zero_of_re_trace_eq_zero'`). Wilde, *Quantum Information Theory* (2nd ed.), Theorem
11.9.5, lemma (ii); Nielsen & Chuang §2.4.1 (post-measurement state `Mₓ ρ Mₓ† / p(x)`).

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Ch11/MeasuredCQKraus.lean` (Apache-2.0). On this
substrate `ContinuousLinearMap.postState` normalises by the complex trace `tr(Nₓ† Nₓ ρ)⁻¹` rather
than by the real Born weight, so the cancellation goes through `R50Aux.trace_onLeft_eq_bornProb`
(`tr(Nₓ† Nₓ ρ) = p(x)` as a complex number, for `Nₓ = Mₓ ⊗ 1`).
-/

open ContinuousLinearMap InnerProductSpace
open scoped TensorProduct InnerProductSpace

namespace Wilde.Ch11

open AxQM

variable {A B : QSystem} {r : ℕ}

namespace R50Aux

/-- For a state, the Born normaliser of `m.onLeft B` is the real Born probability:
`tr(Nₓ† Nₓ ρ) = p(x)` in `ℂ` (the trace of the positive operator `Nₓ ρ Nₓ†` is real; N&C §2.4.1,
Wilde eq. (4.93)). -/
theorem trace_onLeft_eq_bornProb {ι : Type*} [Fintype ι] (m : Measurement ι A)
    (ρ : State (A ⊗ B)) (x : ι) :
    LinearMap.trace ℂ (A ⊗ B).space
        ((adjoint ((m.onLeft B).op x) ∘L (m.onLeft B).op x ∘L ρ.op
          : (A ⊗ B).space →L[ℂ] (A ⊗ B).space) : (A ⊗ B).space →ₗ[ℂ] (A ⊗ B).space)
      = ((m.onLeft B).bornProb ρ x : ℂ) := by
  rw [← ContinuousLinearMap.trace_postOp,
    ContinuousLinearMap.trace_postOp_eq_ofReal_re _ ρ.isDensity.isPositive,
    Measurement.bornProb_eq_re_trace_postOp]

end R50Aux

/-- The post-measurement operator of `m.onLeft B`, as a linear map on the raw tensor carrier (generic in
the systems, so that the carrier unfolds by `rfl` without a concrete-instance comparison). -/
theorem postOp_onLeft_toLinearMap {ι : Type*} [Fintype ι] (m : Measurement ι A) (ρ : State (A ⊗ B))
    (x : ι) :
    ((ContinuousLinearMap.postOp (m.onLeft B).op ρ.op x).toLinearMap
        : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space)
      = ((TensorProduct.mapL (m.op x) (1 : B.space →L[ℂ] B.space) ∘L ρ.op
            ∘L adjoint (TensorProduct.mapL (m.op x) (1 : B.space →L[ℂ] B.space))
              : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space)
          : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space) := rfl

set_option synthInstance.maxHeartbeats 50000 in
/-- `measuredCQ` in post-measurement form: `∑ₓ |x⟩⟨x| ⊗ Tr_A[Mₓ ρ Mₓ†]` (the Born weight cancels the
normalisation, and a zero-probability outcome contributes `0` on both sides). -/
theorem measuredCQ_op' (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    (measuredCQ m ρ).op
      = ∑ x, TensorProduct.mapL (rankOne ℂ (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single x 1))
          (LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space)
            ((ContinuousLinearMap.postOp (m.onLeft B).op ρ.op x).toLinearMap
              : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space))) := by
  rw [measuredCQ, State.mix_op]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  -- Work on the raw tensor carrier `A.space ⊗[ℂ] B.space`, where the partial-trace and `mapL`
  -- lemmas are stated (`(A ⊗ B).space` unfolds to it only at default transparency).
  set b := stdOrthonormalBasis ℂ A.space
  set R := rankOne ℂ (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single x (1 : ℂ))
  let P : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space :=
    ContinuousLinearMap.postOp (m.onLeft B).op ρ.op x
  have htr0 := Measurement.bornProb_eq_re_trace_postOp (m.onLeft B) ρ x
  by_cases h : (m.onLeft B).bornProb ρ x ≠ 0
  · rw [dite_eq_left h]
    set c : ℂ := ((RCLike.re (LinearMap.trace ℂ (A ⊗ B).space
      (ContinuousLinearMap.postOp (m.onLeft B).op ρ.op x : (A ⊗ B).space →ₗ[ℂ] (A ⊗ B).space)) : ℝ) : ℂ)⁻¹
      with hc
    have hpc : ((m.onLeft B).bornProb ρ x : ℂ) * c = 1 := by
      rw [hc, ← Measurement.bornProb_eq_re_trace_postOp]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h)
    change ((m.onLeft B).bornProb ρ x : ℂ) • TensorProduct.mapL R
        (LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft b
          (((c • P : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space))
            : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space)))
      = TensorProduct.mapL R (LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft b
          (P : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space)))
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.partialTraceLeft_smul, map_smul,
      TensorProduct.mapL_smul_right, smul_smul, hpc, one_smul]
  · rw [dite_eq_right h]
    have hp : (m.onLeft B).bornProb ρ x = 0 := not_not.mp h
    rw [hp] at htr0
    have hT0 : P = 0 :=
      Wilde.Core.ContinuousLinearMap.IsPositive.eq_zero_of_re_trace_eq_zero'
        (ContinuousLinearMap.postOp_isPositive _ ρ.isDensity.isPositive x) htr0.symm
    have hz : TensorProduct.mapL R (LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft b
        (P : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space))) = 0 := by
      rw [hT0, ContinuousLinearMap.toLinearMap_zero, ← LinearMap.partialTraceLeftLM_apply, map_zero,
        map_zero, Wilde.Core.mapL_zero_right]
    rw [hp, Complex.ofReal_zero, zero_smul]
    exact hz.symm

/-- **The measured cq state is the Kraus sum of the measurement channel** (lemma (ii)):
`(measuredCQ m ρ).op = ∑_{x,i} K_{x,i} ρ K_{x,i}†` with `K_{x,i} = (|x⟩⟨aᵢ| ⊗ 1)(Mₓ ⊗ 1)`. -/
theorem measuredCQ_op (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    (measuredCQ m ρ).op
      = krausSumₗ (Wilde.Core.measKraus (F := B.space) (EuclideanSpace.basisFun (Fin r) ℂ)
          (stdOrthonormalBasis ℂ A.space) m.op) ρ.op := by
  refine (measuredCQ_op' m ρ).trans (Eq.trans ?_ (Wilde.Core.krausSumₗ_measKraus (F := B.space)
    (EuclideanSpace.basisFun (Fin r) ℂ) (stdOrthonormalBasis ℂ A.space) m.op ρ.op).symm)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  rfl

end Wilde.Ch11
