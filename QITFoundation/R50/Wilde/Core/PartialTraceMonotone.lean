/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ToMathlib.Analysis.InnerProductSpace.TraceNorm
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import QITFoundation.Mathlib.TraceNormTensor
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.NC.Ch9.Theorem9_4
import AxQM.Postulates.API.Fidelity
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.QA.Postulates.StateSpace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import AxQM.Postulates.API.FidelityPure
import AxQM.Postulates.API.PureState
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Wilde.Core.PureStateTraceDistance

/-! # Partial-trace contraction and the general-state fidelity upper bound

Ported from the Apache-2.0 formalization of Wilde's text by the same author. Positivity and trace preservation
(N&C Theorem 9.2) give contraction; optimal purifications then give Wilde Theorem 9.3.1.
-/

namespace Wilde.Core

open AxQM ContinuousLinearMap
open scoped TensorProduct

variable {S R : QSystem}

/-- Partial trace over the right factor, bundled on continuous linear maps. -/
noncomputable def partialTraceRightSuper (S R : QSystem) :
    ((S ⊗ R).space →L[ℂ] (S ⊗ R).space) →ₗ[ℂ] (S.space →L[ℂ] S.space) :=
  (LinearMap.toContinuousLinearMap :
      (S.space →ₗ[ℂ] S.space) ≃ₗ[ℂ] (S.space →L[ℂ] S.space)).toLinearMap
    ∘ₗ LinearMap.partialTraceRightLM (stdOrthonormalBasis ℂ R.space)
    ∘ₗ (ContinuousLinearMap.coeLM ℂ)

/-- The bundled superoperator agrees with the linear-map partial trace. -/
theorem partialTraceRightSuper_apply (X : (S ⊗ R).space →L[ℂ] (S ⊗ R).space) :
    partialTraceRightSuper S R X
      = (LinearMap.partialTraceRight (stdOrthonormalBasis ℂ R.space)
          (X.toLinearMap : S.space ⊗[ℂ] R.space →ₗ[ℂ] S.space ⊗[ℂ] R.space)).toContinuousLinearMap :=
  rfl

/-- Partial trace contracts the trace norm of self-adjoint operators (N&C Theorem 9.2). -/
theorem traceNorm_partialTraceRightSuper_le (X : (S ⊗ R).space →L[ℂ] (S ⊗ R).space)
    (hX : IsSelfAdjoint X) :
    (partialTraceRightSuper S R X).traceNorm ≤ X.traceNorm := by
  refine ContinuousLinearMap.traceNorm_map_le_of_isPositive_of_trace_eq _ ?_ ?_ hX
  · intro A hA
    exact LinearMap.partialTraceRight_isPositive (stdOrthonormalBasis ℂ R.space) hA
  · intro A
    rw [partialTraceRightSuper_apply, LinearMap.coe_toContinuousLinearMap]
    exact LinearMap.trace_partialTraceRight (stdOrthonormalBasis ℂ R.space) A.toLinearMap

/-- The general-state upper fidelity bound, Wilde Theorem 9.3.1. -/
theorem traceDistance_le_sqrt_one_sub_fidelity_sq (ρ σ : State S) :
    ρ.traceDistance σ ≤ Real.sqrt (1 - (ρ.fidelity σ) ^ 2) := by
  obtain ⟨ψ, φ, hψ, hφ, hov⟩ := (State.isGreatest_norm_overlap_purification ρ σ).1
  have hfid : ψ.toState.fidelity φ.toState = ρ.fidelity σ := by
    rw [State.fidelity_toState_toState, ← PureState.overlap_def, ← hov]
  have hsa : IsSelfAdjoint (ψ.toState.op - φ.toState.op) :=
    (ψ.toState.isDensity.1.isSelfAdjoint).sub (φ.toState.isDensity.1.isSelfAdjoint)
  have hsub : ρ.op - σ.op
      = partialTraceRightSuper S S (ψ.toState.op - φ.toState.op) := by
    rw [map_sub, ← hψ, ← hφ]; rfl
  have hmono : ρ.traceDistance σ ≤ ψ.toState.traceDistance φ.toState := by
    rw [State.traceDistance_eq, State.traceDistance_eq, hsub]
    exact div_le_div_of_nonneg_right (traceNorm_partialTraceRightSuper_le _ hsa) (by norm_num)
  calc ρ.traceDistance σ ≤ ψ.toState.traceDistance φ.toState := hmono
    _ ≤ Real.sqrt (1 - (ψ.toState.fidelity φ.toState) ^ 2) :=
        traceDistance_toState_le_sqrt_one_sub_fidelity_sq ψ φ
    _ = Real.sqrt (1 - (ρ.fidelity σ) ^ 2) := by rw [hfid]

end Wilde.Core
