/- Port of the supplied upstream-Wilde Apache-2.0 source; Wilde QIT, §21.6.
The amplitude-damping superoperator and its action on density operators. -/
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.Wilde.Ch21.AmplitudeDampingChannel

open AxQM ContinuousLinearMap

noncomputable section

namespace Wilde.Ch21

/-- The amplitude-damping superoperator `X ↦ E₀ X E₀† + E₁ X E₁†`. -/
def adSuperop (γ : ℝ) :
    (qubit.space →L[ℂ] qubit.space) →ₗ[ℂ] (qubit.space →L[ℂ] qubit.space) :=
  ContinuousLinearMap.krausSumₗ (adKraus γ)

/-- The amplitude-damping state map acts by its Kraus-sum superoperator. -/
theorem ampDampState_op (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ρ : State qubit) :
    (ampDampState γ hγ0 hγ1 ρ).op = adSuperop γ ρ.op := rfl

end Wilde.Ch21

end
