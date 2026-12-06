import QITFoundation.Postulates.QSystem
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture

/-!
# Channels between quantum systems

The trace-preserving and channel predicates of Wilde Definition 4.4.3,
ported from the supplied Apache-2.0 Wilde.Core.IsometricExtension source.
-/

open AxQM

namespace Wilde.Core

variable {S T : QSystem}

/-- Trace preservation for a superoperator between systems: the complex trace
is preserved on every operator (Wilde Definition 4.4.3, clause iii). -/
def IsTracePreserving
    (Φ : (S.space →L[ℂ] S.space) →ₗ[ℂ] (T.space →L[ℂ] T.space)) : Prop :=
  ∀ A : S.space →L[ℂ] S.space,
    LinearMap.trace ℂ T.space ((Φ A : T.space →L[ℂ] T.space) : T.space →ₗ[ℂ] T.space)
      = LinearMap.trace ℂ S.space ((A : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)

/-- A quantum channel between independent systems is a completely positive,
trace-preserving linear map on operators (Wilde Definition 4.4.3). -/
def IsChannelBetween
    (Φ : (S.space →L[ℂ] S.space) →ₗ[ℂ] (T.space →L[ℂ] T.space)) : Prop :=
  ContinuousLinearMap.IsCompletelyPositive Φ ∧ IsTracePreserving Φ

end Wilde.Core
