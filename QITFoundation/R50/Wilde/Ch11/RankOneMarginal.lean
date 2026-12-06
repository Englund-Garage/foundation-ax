/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import ToMathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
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
import AxQM.Postulates.API.SquareRootMeasurement
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.R50.QA.Postulates.Measurement
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Ch11.Exercise11_9_8
import QITFoundation.R50.Wilde.Ch11.GammaDilation
import QITFoundation.R50.Wilde.Ch11.MeasuredCQKraus
import QITFoundation.R50.Wilde.Ch11.MeasuredCQMarginal
import QITFoundation.R50.Wilde.Core.LeftDilation
import QITFoundation.R50.Wilde.Core.MeasurementKraus
import QITFoundation.R50.Wilde.Core.RankOneSandwich
import QITFoundation.R50.Wilde.Core.SqrtRankOne

/-!
# The rank-one reduction of the Γ-dilated marginal

Wilde, *Quantum Information Theory* (2nd ed.), Theorem 11.9.5 and Exercise 11.9.7 (step (vi) of the
uncertainty principle with quantum memory): for a rank-one POVM element `Γ^z = |v⟩⟨v|` the
post-measurement operator `(√Γ^z ⊗ 1) ρ (√Γ^z ⊗ 1)†` is a product `|v̂⟩⟨v̂| ⊗ τ` with `v̂ = v/‖v‖`, so
the `Z'AB`-marginal of the Γ-dilated state `ω = V ρ V†` (`gammaDilated`) is a register-flagged
mixture of products and has the entropy of the measured cq state `measuredCQ`.

## Main results

* `Wilde.Core.conj_mapL_cfc_sqrt_rankOne` — `(√|v⟩⟨v| ⊗ 1) ρ (√|v⟩⟨v| ⊗ 1)† = |v̂⟩⟨v̂| ⊗ Tr_E[…]`;
* `Wilde.Ch11.adjoint_gammaBlock_comp_gammaBlock` — `Vₖ† Vₗ = δₖₗ (Mₖ† Mₖ ⊗ 1)`;
* `Wilde.Ch11.adjoint_gammaIsometry_conj_mapL_one_reducedRight` — `V†(1_Z ⊗ ω_{Z'AB})V` is the
  Γ-pinched operator `∑ₖ (Γₖ ⊗ 1) ρ (Γₖ ⊗ 1)†`;
* `Wilde.Ch11.gammaDilated_reducedRight_eq_mix` — `ω_{Z'AB} = ∑ₖ pₖ |k⟩⟨k| ⊗ |v̂ₖ⟩⟨v̂ₖ| ⊗ σₖ`;
* `Wilde.Ch11.gammaDilated_reducedRight_vonNeumannEntropy` — `H(Z'AB)_ω = H(ZB)_τ`.

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Ch11/RankOneMarginal.lean` (Apache-2.0) for the R50
rebuild. The source's `Wilde.Core.mapL_rankOne_self_one_conj` is not needed by any listed declaration
and is not ported.
-/

open AxQM ContinuousLinearMap InnerProductSpace
open scoped TensorProduct InnerProductSpace


namespace Wilde.Core

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {κ : Type*} [Fintype κ]

/-- **The rank-one post-measurement operator is a product**: for `M = √(|v⟩⟨v|)`,
`(M ⊗ 1) ρ (M ⊗ 1)† = |v̂⟩⟨v̂| ⊗ Tr_E[(M ⊗ 1) ρ (M ⊗ 1)†]` with `v̂ = ‖v‖⁻¹ v`. -/
theorem conj_mapL_cfc_sqrt_rankOne (a : OrthonormalBasis κ ℂ E) (v : E)
    (ρ : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) :
    TensorProduct.mapL (cfc Real.sqrt (rankOne ℂ v v)) (1 : F →L[ℂ] F) ∘L ρ
        ∘L adjoint (TensorProduct.mapL (cfc Real.sqrt (rankOne ℂ v v)) (1 : F →L[ℂ] F))
      = TensorProduct.mapL (rankOne ℂ (((‖v‖⁻¹ : ℝ) : ℂ) • v) (((‖v‖⁻¹ : ℝ) : ℂ) • v))
          (LinearMap.toContinuousLinearMap (LinearMap.partialTraceLeft a
            ((TensorProduct.mapL (cfc Real.sqrt (rankOne ℂ v v)) (1 : F →L[ℂ] F) ∘L ρ
              ∘L adjoint (TensorProduct.mapL (cfc Real.sqrt (rankOne ℂ v v)) (1 : F →L[ℂ] F))
                : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F))) := by
  set w : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hw
  have hsq : cfc Real.sqrt (rankOne ℂ v v) = rankOne ℂ w v := by
    have h := InnerProductSpace.rankOne_smul_smul ((‖v‖⁻¹ : ℝ) : ℂ) (1 : ℂ) v v
    rw [one_smul, map_one, mul_one] at h
    rw [cfc_real_sqrt_rankOne_self, hw, h]
  by_cases hv : v = 0
  · have hM : cfc Real.sqrt (rankOne ℂ v v) = 0 := by
      rw [cfc_real_sqrt_rankOne_self, hv, norm_zero, inv_zero, Complex.ofReal_zero, zero_smul]
    rw [hM, TensorProduct.mapL_zero_left, ContinuousLinearMap.zero_comp, ContinuousLinearMap.toLinearMap_zero,
      ← LinearMap.partialTraceLeftLM_apply]
    erw [map_zero]
    rw [map_zero, mapL_zero_right]
  · have hw1 : ‖w‖ = 1 := by
      rw [hw, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hadjR : adjoint (rankOne ℂ w v) = rankOne ℂ v w := InnerProductSpace.adjoint_rankOne w v
    rw [hsq, TensorProduct.mapL_adjoint, ← ContinuousLinearMap.star_eq_adjoint (1 : F →L[ℂ] F), star_one,
      hadjR]
    have hcore : TensorProduct.mapL (rankOne ℂ w v) (1 : F →L[ℂ] F) ∘L ρ
          ∘L TensorProduct.mapL (rankOne ℂ v w) (1 : F →L[ℂ] F)
        = TensorProduct.mapL (rankOne ℂ w w) (LinearMap.toContinuousLinearMap
            (LinearMap.partialTraceLeft a (TensorProduct.map (rankOne ℂ v v : E →ₗ[ℂ] E) LinearMap.id
              ∘ₗ (ρ : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F)))) := by
      apply ContinuousLinearMap.coe_injective
      rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, TensorProduct.mapL_toLinearMap,
        TensorProduct.mapL_toLinearMap, TensorProduct.mapL_toLinearMap, ContinuousLinearMap.one_def,
        ContinuousLinearMap.coe_id, LinearMap.coe_toContinuousLinearMap,
        LinearMap.tensorMap_rankOne_id_comp_comp a w v]
    rw [hcore]
    congr 1
    rw [TensorProduct.mapL_toLinearMap, LinearMap.coe_toContinuousLinearMap,
      LinearMap.partialTraceLeft_tensorMap, InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, hw1,
      RCLike.ofReal_one, one_pow, one_smul]

end Wilde.Core

namespace Wilde.Ch11

open AxQM

variable {A B : QSystem} {r : ℕ}

/-- The blocks of the Γ-isometry are mutually orthogonal: `Vₖ† Vₗ = δₖₗ (Mₖ†Mₖ ⊗ 1)`. -/
theorem adjoint_gammaBlock_comp_gammaBlock (m : Measurement (Fin r) A) (B : QSystem) (k l : Fin r) :
    LinearMap.adjoint (gammaBlock m B k) ∘ₗ gammaBlock m B l
      = if k = l then TensorProduct.map ((adjoint (m.op k) ∘L m.op k : A.space →L[ℂ] A.space)
          : A.space →ₗ[ℂ] A.space) LinearMap.id else 0 := by
  have hmid : LinearMap.restrictLeft (regBasis r) k ∘ₗ (LinearMap.embedLeft (regBasis r) l
      ∘ₗ TensorProduct.map (m.op l : A.space →ₗ[ℂ] A.space) (LinearMap.id : B.space →ₗ[ℂ] B.space))
      = (if k = l then LinearMap.id else 0)
        ∘ₗ TensorProduct.map (m.op l : A.space →ₗ[ℂ] A.space) (LinearMap.id : B.space →ₗ[ℂ] B.space) := by
    rw [← LinearMap.comp_assoc, LinearMap.restrictLeft_comp_embedLeft]
  have hraw : (TensorProduct.map ((adjoint (m.op k) : A.space →L[ℂ] A.space) : A.space →ₗ[ℂ] A.space)
        (LinearMap.id : B.space →ₗ[ℂ] B.space) ∘ₗ LinearMap.restrictLeft (regBasis r) k)
      ∘ₗ (LinearMap.embedLeft (regBasis r) l
        ∘ₗ TensorProduct.map (m.op l : A.space →ₗ[ℂ] A.space) (LinearMap.id : B.space →ₗ[ℂ] B.space))
      = if k = l then TensorProduct.map ((adjoint (m.op k) ∘L m.op k : A.space →L[ℂ] A.space)
          : A.space →ₗ[ℂ] A.space) LinearMap.id else 0 := by
    rw [LinearMap.comp_assoc, hmid]
    split_ifs with h
    · subst h
      rw [LinearMap.id_comp, ← TensorProduct.map_comp, LinearMap.id_comp, ContinuousLinearMap.toLinearMap_comp]
    · rw [LinearMap.zero_comp, LinearMap.comp_zero]
  rw [adjoint_gammaBlock, gammaBlock]
  exact hraw

/-- The compression `V†(1_Z ⊗ ω_{Z'AB})V`, at the LinearMap tier, as the double sum over blocks. -/
theorem adjoint_gammaIsometry_conj_mapL_one_reducedRight_toLinearMap (m : Measurement (Fin r) A)
    (ρ : State (A ⊗ B)) :
    ((adjoint (gammaIsometry m B)
        ∘L TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
            (gammaDilated m ρ).reducedRight.op
        ∘L gammaIsometry m B : (A ⊗ B).space →L[ℂ] (A ⊗ B).space) : (A ⊗ B).space →ₗ[ℂ] (A ⊗ B).space)
      = ∑ k, ∑ l, (LinearMap.adjoint (gammaBlock m B k) ∘ₗ gammaBlock m B l) ∘ₗ ρ.op.toLinearMap
          ∘ₗ LinearMap.adjoint (LinearMap.adjoint (gammaBlock m B k) ∘ₗ gammaBlock m B l) := by
  -- The source's operator-level `rw` chain does not fire upstream: `mapL 1 ω` lives on the raw carrier
  -- `(qudit r).space ⊗[ℂ] _` while `gammaIsometry` lands in `(qudit r ⊗ _).space`, which agree only up to
  -- unfolding `QSystem.compose`. So the middle factor is computed on the raw carrier and the rest
  -- (`toLinearMap_comp`, `adjoint_toContinuousLinearMap`, `State.reducedRight_op`, all `rfl`) is
  -- closed definitionally.
  have hω : ((TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
        (gammaDilated m ρ).reducedRight.op
        : (qudit r).space ⊗[ℂ] (qudit r ⊗ (A ⊗ B)).space →L[ℂ] (qudit r).space ⊗[ℂ] (qudit r ⊗ (A ⊗ B)).space)
        : (qudit r).space ⊗[ℂ] (qudit r ⊗ (A ⊗ B)).space →ₗ[ℂ] (qudit r).space ⊗[ℂ] (qudit r ⊗ (A ⊗ B)).space)
      = TensorProduct.map LinearMap.id (LinearMap.partialTraceLeft (regBasis r)
          (gammaIsometryₗ m B ∘ₗ ρ.op.toLinearMap ∘ₗ LinearMap.adjoint (gammaIsometryₗ m B))) := by
    rw [TensorProduct.mapL_toLinearMap, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id]
    refine congrArg (TensorProduct.map LinearMap.id) ?_
    calc _ = LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ (qudit r).space)
          (gammaIsometryₗ m B ∘ₗ ρ.op.toLinearMap ∘ₗ LinearMap.adjoint (gammaIsometryₗ m B)) := rfl
      _ = _ := LinearMap.partialTraceLeft_eq_of_basis _ _ _
  refine Eq.trans ?_ (LinearMap.adjoint_leftDilation_conj_tensorMap_id_partialTraceLeft (regBasis r)
    (gammaBlock m B) ρ.op.toLinearMap)
  exact congrArg (fun X ↦ LinearMap.adjoint (gammaIsometryₗ m B) ∘ₗ X ∘ₗ gammaIsometryₗ m B) hω

/-- **The compression of `1_Z ⊗ ω_{Z'AB}` by the Γ-isometry is the Γ-pinched operator**:
`V† (1 ⊗ ω_{Z'AB}) V = ∑ₖ (Γₖ ⊗ 1) ρ (Γₖ ⊗ 1)†` with `Γₖ = Mₖ† Mₖ`. -/
theorem adjoint_gammaIsometry_conj_mapL_one_reducedRight (m : Measurement (Fin r) A)
    (ρ : State (A ⊗ B)) :
    adjoint (gammaIsometry m B)
        ∘L TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
            (gammaDilated m ρ).reducedRight.op
        ∘L gammaIsometry m B
      = ∑ k, TensorProduct.mapL (adjoint (m.op k) ∘L m.op k) (1 : B.space →L[ℂ] B.space) ∘L ρ.op
          ∘L adjoint (TensorProduct.mapL (adjoint (m.op k) ∘L m.op k) (1 : B.space →L[ℂ] B.space)) := by
  apply ContinuousLinearMap.coe_injective
  rw [adjoint_gammaIsometry_conj_mapL_one_reducedRight_toLinearMap, ContinuousLinearMap.toLinearMap_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hadj2 : ∀ l, LinearMap.adjoint (LinearMap.adjoint (gammaBlock m B k) ∘ₗ gammaBlock m B l)
      = LinearMap.adjoint (gammaBlock m B l) ∘ₗ gammaBlock m B k := fun l =>
    (LinearMap.adjoint_comp _ _).trans (by rw [LinearMap.adjoint_adjoint])
  simp_rw [hadj2, adjoint_gammaBlock_comp_gammaBlock]
  rw [Finset.sum_eq_single k
      (fun x _ hx => by rw [ite_eq_right (Ne.symm hx)]; exact LinearMap.zero_comp _)
      (fun h => absurd (Finset.mem_univ k) h), ite_eq_left rfl]
  have hadjX : adjoint (TensorProduct.mapL (adjoint (m.op k) ∘L m.op k) (1 : B.space →L[ℂ] B.space))
      = TensorProduct.mapL (adjoint (m.op k) ∘L m.op k) (1 : B.space →L[ℂ] B.space) := by
    rw [TensorProduct.mapL_adjoint, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint (1 : B.space →L[ℂ] B.space), star_one]
  -- As above: `ρ.op` lives on `(A ⊗ B).space`, `mapL _ 1` on the raw `A.space ⊗[ℂ] B.space`, so the two
  -- outer factors are converted on the raw carrier and the composite is matched definitionally.
  have hG : ((TensorProduct.mapL (adjoint (m.op k) ∘L m.op k) (1 : B.space →L[ℂ] B.space)
        : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space) : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space)
      = TensorProduct.map ((adjoint (m.op k) ∘L m.op k : A.space →L[ℂ] A.space) : A.space →ₗ[ℂ] A.space)
          LinearMap.id := by
    rw [TensorProduct.mapL_toLinearMap, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id]
  have hGadj : ((adjoint (TensorProduct.mapL (adjoint (m.op k) ∘L m.op k) (1 : B.space →L[ℂ] B.space))
        : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space) : A.space ⊗[ℂ] B.space →ₗ[ℂ] A.space ⊗[ℂ] B.space)
      = TensorProduct.map ((adjoint (m.op k) ∘L m.op k : A.space →L[ℂ] A.space) : A.space →ₗ[ℂ] A.space)
          LinearMap.id := by
    rw [hadjX, hG]
  exact (congrArg₂ (fun X Y ↦ X ∘ₗ ρ.op.toLinearMap ∘ₗ Y) hG hGadj).symm

/-- The pure state `v/‖v‖` of a nonzero vector. -/
noncomputable def pureOfNeZero (v : A.space) (hv : v ≠ 0) : PureState A :=
  ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

open Classical in
/-- The normalised vector of a rank-one POVM element, defaulting to `ψ₀` when the element vanishes
(that outcome then has Born weight `0`, so the choice never matters). -/
noncomputable def unitOf (ψ₀ : PureState A) (v : A.space) : PureState A :=
  if hv : v = 0 then ψ₀ else pureOfNeZero v hv

theorem unitOf_vec_of_ne_zero (ψ₀ : PureState A) {v : A.space} (hv : v ≠ 0) :
    (unitOf ψ₀ v).vec = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
  rw [unitOf, dite_eq_right hv]
  rfl

/-- **The `Z'AB`-marginal of the Γ-dilated state, for rank-one `Γ`, is a register-flagged mixture of
products** `∑ₖ pₖ |k⟩⟨k| ⊗ |v̂ₖ⟩⟨v̂ₖ| ⊗ σₖ` with the same weights and `B`-blocks as `measuredCQ`. -/
theorem gammaDilated_reducedRight_eq_mix (Γ : POVM (Fin r) ℂ A.space) (v : Fin r → A.space)
    (hv : ∀ z, Γ.elements z = rankOne ℂ (v z) (v z)) (ψ₀ : PureState A) (ρ : State (A ⊗ B)) :
    (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight
      = State.mix (fun x => ((Measurement.ofPOVM Γ).onLeft B).bornProb ρ x)
          (fun _ => Measurement.bornProb_nonneg _ _ _) (Measurement.sum_bornProb_eq_one _ _)
          (fun k => (quditBasis k).toState.tmul ((unitOf ψ₀ (v k)).toState.tmul
            (if h : ((Measurement.ofPOVM Γ).onLeft B).bornProb ρ k ≠ 0
              then (((Measurement.ofPOVM Γ).onLeft B).postMeasurement ρ k h).reducedRight
              else ρ.reducedRight))) := by
  refine State.ext ?_
  rw [gammaDilated_reducedRight_op, State.mix_op]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [State.tmul_op, State.tmul_op, PureState.toState_op, PureState.toState_op, regBasis_apply]
  erw [← TensorProduct.mapL_smul_right, ← TensorProduct.mapL_smul_right]
  rw [bornProb_smul_post_reducedRight_op]
  congr 1
  rw [R50Aux.postOp_onLeft_toLinearMap]
  change TensorProduct.mapL ((Measurement.ofPOVM Γ).op k) (1 : B.space →L[ℂ] B.space) ∘L ρ.op
    ∘L adjoint (TensorProduct.mapL ((Measurement.ofPOVM Γ).op k) (1 : B.space →L[ℂ] B.space)) = _
  rw [Measurement.ofPOVM_op, hv k]
  by_cases hvk : v k = 0
  · rw [hvk]
    have h0 : cfc Real.sqrt (rankOne ℂ (0 : A.space) (0 : A.space)) = 0 := by
      rw [Wilde.Core.cfc_real_sqrt_rankOne_self, norm_zero, inv_zero, Complex.ofReal_zero, zero_smul]
    rw [h0, TensorProduct.mapL_zero_left, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.toLinearMap_zero, ← LinearMap.partialTraceLeftLM_apply]
    erw [map_zero]
    rw [map_zero, Wilde.Core.mapL_zero_right]
  · rw [unitOf_vec_of_ne_zero ψ₀ hvk]
    exact Wilde.Core.conj_mapL_cfc_sqrt_rankOne (stdOrthonormalBasis ℂ A.space) (v k) ρ.op

/-- **`H(Z'AB)_ω = H(ZB)_τ`** for rank-one `Γ` (Exercise 11.9.7's reduction): both are
`H(p) + ∑ₖ pₖ H(σₖ)`, the pure factor `|v̂ₖ⟩⟨v̂ₖ|` contributing nothing. -/
theorem gammaDilated_reducedRight_vonNeumannEntropy (Γ : POVM (Fin r) ℂ A.space)
    (hΓ : ∀ z, ∃ v : A.space, Γ.elements z = rankOne ℂ v v) (ψ₀ : PureState A) (ρ : State (A ⊗ B)) :
    (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.vonNeumannEntropy
      = (measuredCQ (Measurement.ofPOVM Γ) ρ).vonNeumannEntropy := by
  rw [gammaDilated_reducedRight_eq_mix Γ (fun z => Classical.choose (hΓ z))
      (fun z => Classical.choose_spec (hΓ z)) ψ₀ ρ,
    vonNeumannEntropy_mix_quditBasis_tmul, measuredCQ, vonNeumannEntropy_mix_quditBasis_tmul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [State.vonNeumannEntropy_tmul, PureState.vonNeumannEntropy_toState_eq_zero, zero_add]

end Wilde.Ch11
