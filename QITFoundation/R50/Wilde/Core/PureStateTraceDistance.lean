import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.InnerProductSpace.TraceNormRank
import QITFoundation.Mathlib.TraceNorm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Algebra.Order.Chebyshev
import AxQM.Postulates.API.BlochHSOverlap
import AxQM.Postulates.API.FidelityPure
import AxQM.Postulates.API.Fidelity
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.QA.Postulates.StateSpace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import AxQM.Postulates.API.HSOverlap
import AxQM.Postulates.API.Purity
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.RankOneTrace
import AxQM.Postulates.API.Mixture
import AxQM.Postulates.API.TraceDistance

/-! Pure-state Fuchs–van de Graaf upper bound, ported from the supplied Apache-2.0
the Wilde formalization source. Trace distance uses the normalized convention of N&C §9.2.1.
The rank-two Schatten comparison avoids any ambient-dimension factor. -/

namespace Wilde.Core

open AxQM ContinuousLinearMap Module InnerProductSpace

variable {S : QSystem}

/-- Fidelity of unit vectors is at most one, by Cauchy–Schwarz. -/
theorem fidelity_toState_le_one (ψ φ : PureState S) : ψ.toState.fidelity φ.toState ≤ 1 := by
  rw [State.fidelity_toState_toState]
  calc ‖inner ℂ ψ.vec φ.vec‖ ≤ ‖ψ.vec‖ * ‖φ.vec‖ := norm_inner_le_norm _ _
       _ = 1 := by rw [ψ.normalized, φ.normalized, one_mul]

/-- A rank-one pure-state projector has purity one. -/
theorem purity_toState (ψ : PureState S) : ψ.toState.purity = 1 := by
  have h := State.fidelity_toState_sq_eq_hsOverlap ψ ψ.toState
  rw [State.fidelity_self] at h
  rw [← State.hsOverlap_self, ← h]
  norm_num

/-- The range of the difference lies in the span of the two state vectors. -/
theorem finrank_range_sub_toState_op_le (ψ φ : PureState S) :
    finrank ℂ (LinearMap.range ((ψ.toState.op - φ.toState.op : S →L[ℂ] S) : S →ₗ[ℂ] S)) ≤ 2 := by
  classical
  have hle : LinearMap.range ((ψ.toState.op - φ.toState.op : S →L[ℂ] S) : S →ₗ[ℂ] S)
      ≤ Submodule.span ℂ (({ψ.vec, φ.vec} : Finset S.space) : Set S.space) := by
    rintro y ⟨x, rfl⟩
    have hx : (ψ.toState.op - φ.toState.op : S →L[ℂ] S) x
        = (inner ℂ ψ.vec x : ℂ) • ψ.vec - (inner ℂ φ.vec x : ℂ) • φ.vec := by
      simp [PureState.toState_op, rankOne_apply]
    show ((ψ.toState.op - φ.toState.op : S →L[ℂ] S) : S →ₗ[ℂ] S) x ∈ _
    rw [ContinuousLinearMap.coe_coe, hx]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  calc finrank ℂ (LinearMap.range ((ψ.toState.op - φ.toState.op : S →L[ℂ] S) : S →ₗ[ℂ] S))
      ≤ finrank ℂ (Submodule.span ℂ (({ψ.vec, φ.vec} : Finset S.space) : Set S.space)) :=
        Submodule.finrank_mono hle
    _ ≤ ({ψ.vec, φ.vec} : Finset S.space).card := finrank_span_finset_le_card _
    _ ≤ 2 := by simpa using Finset.card_insert_le ψ.vec ({φ.vec} : Finset S.space)

/-- The squared Hilbert–Schmidt norm of the projector difference is `2 - 2F²`. -/
theorem re_trace_adjoint_comp_sub_toState_op (ψ φ : PureState S) :
    RCLike.re (LinearMap.trace ℂ S
        (((adjoint (ψ.toState.op - φ.toState.op)).comp (ψ.toState.op - φ.toState.op) :
          S →L[ℂ] S) : S →ₗ[ℂ] S))
      = 2 - 2 * (ψ.toState.fidelity φ.toState) ^ 2 := by
  have hadj : adjoint (ψ.toState.op - φ.toState.op) = ψ.toState.op - φ.toState.op := by
    have h1 : IsSelfAdjoint (ψ.toState.op - φ.toState.op) :=
      ψ.toState.isPositive_op.isSelfAdjoint.sub φ.toState.isPositive_op.isSelfAdjoint
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact h1
  rw [hadj, ← ContinuousLinearMap.mul_def, sub_mul, mul_sub, mul_sub]
  simp only [ContinuousLinearMap.toLinearMap_sub, map_sub]
  have e1 : RCLike.re (LinearMap.trace ℂ S ((ψ.toState.op * ψ.toState.op : S →L[ℂ] S) : S →ₗ[ℂ] S))
      = 1 := purity_toState ψ
  have e2 : RCLike.re (LinearMap.trace ℂ S ((φ.toState.op * φ.toState.op : S →L[ℂ] S) : S →ₗ[ℂ] S))
      = 1 := purity_toState φ
  have e3 : RCLike.re (LinearMap.trace ℂ S ((ψ.toState.op * φ.toState.op : S →L[ℂ] S) : S →ₗ[ℂ] S))
      = (ψ.toState.fidelity φ.toState) ^ 2 :=
    (State.fidelity_toState_sq_eq_hsOverlap ψ φ.toState).symm
  have e4 : RCLike.re (LinearMap.trace ℂ S ((φ.toState.op * ψ.toState.op : S →L[ℂ] S) : S →ₗ[ℂ] S))
      = (ψ.toState.fidelity φ.toState) ^ 2 := by
    have hcomm := State.hsOverlap_comm ψ.toState φ.toState
    rw [State.hsOverlap, State.hsOverlap] at hcomm
    rw [← hcomm]
    exact e3
  linarith [e1, e2, e3, e4]

/-- The Fuchs–van de Graaf upper bound for pure states (N&C §9.2.3). -/
theorem traceDistance_toState_le_sqrt_one_sub_fidelity_sq (ψ φ : PureState S) :
    ψ.toState.traceDistance φ.toState
      ≤ Real.sqrt (1 - (ψ.toState.fidelity φ.toState) ^ 2) := by
  set F := ψ.toState.fidelity φ.toState with hFdef
  have hF0 : 0 ≤ F := State.fidelity_nonneg _ _
  have hF1 : F ≤ 1 := fidelity_toState_le_one ψ φ
  have hnn : 0 ≤ 1 - F ^ 2 := by nlinarith
  have hb := ContinuousLinearMap.traceNorm_sq_le_finrank_range_mul_re_trace_adjoint_comp_self
    (ψ.toState.op - φ.toState.op)
  rw [re_trace_adjoint_comp_sub_toState_op ψ φ] at hb
  have hr : ((finrank ℂ (LinearMap.range ((ψ.toState.op - φ.toState.op : S →L[ℂ] S) :
      S →ₗ[ℂ] S)) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast finrank_range_sub_toState_op_le ψ φ
  have h2 : (ψ.toState.op - φ.toState.op).traceNorm ^ 2 ≤ (2 * Real.sqrt (1 - F ^ 2)) ^ 2 := by
    have hsq : Real.sqrt (1 - F ^ 2) ^ 2 = 1 - F ^ 2 := Real.sq_sqrt hnn
    nlinarith [hb, hr, hnn]
  have h3 : (ψ.toState.op - φ.toState.op).traceNorm ≤ 2 * Real.sqrt (1 - F ^ 2) := by
    have hpos : 0 ≤ 2 * Real.sqrt (1 - F ^ 2) := by positivity
    nlinarith [ContinuousLinearMap.traceNorm_nonneg (ψ.toState.op - φ.toState.op), h2, hpos]
  rw [State.traceDistance_eq]
  linarith

end Wilde.Core
