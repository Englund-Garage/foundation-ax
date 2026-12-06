import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps

/-!
# Relative-entropy tensor cross term

The defining trace identity for the right marginal, used in step S3 of
Wilde's Proposition 19.2.1 (Quantum Information Theory, second edition).
Ported from the Wilde formalization (Apache-2.0).
-/

namespace Wilde.Core

open AxQM ContinuousLinearMap
open scoped TensorProduct

variable {S T : QSystem}

set_option synthInstance.maxHeartbeats 400000 in
/-- Taking the right marginal preserves the trace pairing with `I ⊗ X`. -/
theorem re_trace_mapL_one_comp (ρ : State (S.compose T)) (X : T.space →L[ℂ] T.space) :
    RCLike.re (LinearMap.trace ℂ (S.space ⊗[ℂ] T.space)
        ((TensorProduct.mapL (1 : S.space →L[ℂ] S.space) X).toLinearMap ∘ₗ ρ.op.toLinearMap))
      = RCLike.re (LinearMap.trace ℂ T.space (X.toLinearMap ∘ₗ ρ.reducedRight.op.toLinearMap)) := by
  rw [State.reducedRight_op]
  congr 1
  simpa only [TensorProduct.toLinearMap_mapL, ContinuousLinearMap.toLinearMap_one,
    Module.End.one_eq_id, LinearMap.coe_toContinuousLinearMap] using
    LinearMap.trace_tensorMap_id_comp_eq_trace_comp_partialTraceLeft
    (stdOrthonormalBasis ℂ S.space) X.toLinearMap ρ.op.toLinearMap

end Wilde.Core
