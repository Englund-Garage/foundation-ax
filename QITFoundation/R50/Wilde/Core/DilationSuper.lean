import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.Evolution
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.R50.Wilde.Core.TensorChannelDilation

/-!
# The dilation and its environment map, as linear maps on operators

Ported from the Apache-2.0 formalization of Wilde's text by the same author. `dilationSuperOf` is the superoperator of
the plain dilation `State.dilatedChannel ρ U ω = Tr_C (U (ρ ⊗ ω) U†)`: adjoin the pure ancilla,
conjugate by `U`, trace the ancilla out. `dilationEnvSuperOf` is the same composite with the
partial trace taken over the system instead, giving the environment marginal. Both are composed
from bundled linear factors, so linearity is inherited (N&C §8.2.3; Wilde §5.2.1, §5.2.2).
-/

namespace Wilde.Core

open AxQM
open scoped TensorProduct

variable {S C : QSystem}

/-- **The partial trace over the LEFT factor**, at the continuous-operator tier — the mirror of
`traceOutHom`, and the factor the environment half of a dilation needs. Composed from bundled
pieces so linearity is inherited rather than re-proved. -/
noncomputable def traceOutLeftHom (S T : QSystem) :
    ((S ⊗ T).space →L[ℂ] (S ⊗ T).space) →ₗ[ℂ] (T.space →L[ℂ] T.space) :=
  (LinearMap.toContinuousLinearMap : (T.space →ₗ[ℂ] T.space) ≃ₗ[ℂ]
    (T.space →L[ℂ] T.space)).toLinearMap
    ∘ₗ (LinearMap.partialTraceLeftLM (stdOrthonormalBasis ℂ S.space))
    ∘ₗ ((LinearMap.toContinuousLinearMap :
          (S.space ⊗[ℂ] T.space →ₗ[ℂ] S.space ⊗[ℂ] T.space) ≃ₗ[ℂ]
            (S.space ⊗[ℂ] T.space →L[ℂ] S.space ⊗[ℂ] T.space)).symm.toLinearMap)

/-- **The dilation's superoperator**, plain form: adjoin the pure ancilla `ω`, conjugate by `U`,
trace the ancilla out. A ℂ-linear map on the operators of `S`. -/
noncomputable def dilationSuperOf (S C : QSystem) (U : Evolution (S ⊗ C)) (ω : PureState C) :
    (S.space →L[ℂ] S.space) →ₗ[ℂ] (S.space →L[ℂ] S.space) :=
  (traceOutHom S C)
    ∘ₗ (conjHom U.op (ContinuousLinearMap.adjoint U.op))
    ∘ₗ (mapLRightHom (S := S) (T := C) ω.toState.op)

/-- **The ENVIRONMENT superoperator**: the same composite, tracing out the SYSTEM instead of the
ancilla. Its value on a state's operator is the environment marginal of the dilated joint state. -/
noncomputable def dilationEnvSuperOf (S C : QSystem) (U : Evolution (S ⊗ C)) (ω : PureState C) :
    (S.space →L[ℂ] S.space) →ₗ[ℂ] (C.space →L[ℂ] C.space) :=
  (traceOutLeftHom S C)
    ∘ₗ (conjHom U.op (ContinuousLinearMap.adjoint U.op))
    ∘ₗ (mapLRightHom (S := S) (T := C) ω.toState.op)

/-- **The superoperator computes the dilation**: `(ρ.dilatedChannel U ω).op = Ψ ρ.op`. -/
theorem op_dilatedChannel (ρ : State S) (U : Evolution (S ⊗ C)) (ω : PureState C) :
    (ρ.dilatedChannel U ω).op = dilationSuperOf S C U ω ρ.op := by
  unfold State.dilatedChannel dilationSuperOf traceOutHom conjHom mapLRightHom
  rw [State.reducedLeft_op, Evolution.evolve_op, State.tmul_op]
  rfl

/-- **The environment superoperator computes the environment marginal**:
`((U.evolve (ρ ⊗ ω)).reducedRight).op = Ψ_env ρ.op`. -/
theorem op_dilationEnv (ρ : State S) (U : Evolution (S ⊗ C)) (ω : PureState C) :
    ((U.evolve (ρ.tmul ω.toState)).reducedRight).op = dilationEnvSuperOf S C U ω ρ.op := by
  unfold dilationEnvSuperOf traceOutLeftHom conjHom mapLRightHom
  rw [State.reducedRight_op, Evolution.evolve_op, State.tmul_op]
  rfl

end Wilde.Core
