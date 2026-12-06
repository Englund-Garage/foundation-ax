/- Port of the supplied upstream-Wilde Apache-2.0 source; Wilde §24.2 (support for Exercise 24.2.1).
Only the two LinearMap-tier identities the R50 packet lists are provided here: the isometry of the
Figure-8.13 circuit dilation and the reading of the Kraus sum `krausSumₗ (adKraus γ)` as the
corpus's `ampDampChannel qb γ`. The State-tier antidegradability statements of the original file
are not part of this packet. -/
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Concrete.AmplitudeDampingChannel
import QITFoundation.R50.QA.Concrete.AmplitudeDampingCircuit
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.Wilde.Ch21.AmplitudeDampingChannel

open AxQM AxQM.Concrete ContinuousLinearMap Wilde.Ch21
open scoped TensorProduct

namespace Wilde.Ch24

/-- **The circuit dilation is an isometry** at the LinearMap tier: `V† V = 1` for
`V = U_circuit ∘ embed_{|0⟩}`, from the unitarity of the circuit and the isometry of the
ancilla-append map. -/
theorem adjoint_ampDampCircuitDilation_comp_self (θ : ℝ) :
    LinearMap.adjoint (ampDampCircuitDilation qb θ) ∘ₗ ampDampCircuitDilation qb θ
      = LinearMap.id := by
  unfold ampDampCircuitDilation
  rw [LinearMap.adjoint_comp, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (LinearMap.embedRight qb 0) (ampDampCircuit qb θ)
      (LinearMap.adjoint (ampDampCircuit qb θ)),
    adjoint_ampDampCircuit_comp_self, LinearMap.id_comp, LinearMap.adjoint_embedRight,
    LinearMap.restrictRight_comp_embedRight]
  simp

/-- **The Kraus sum of `adKraus γ` is the corpus's `ampDampChannel qb γ`**, read across the
`ContinuousLinearMap` / `LinearMap` coercion. `Wilde.Ch21.ampDampState` is defined as this Kraus sum. -/
theorem coe_krausSumₗ_adKraus (γ : ℝ) (X : qubit.space →L[ℂ] qubit.space) :
    ((ContinuousLinearMap.krausSumₗ (adKraus γ) X : qubit.space →L[ℂ] qubit.space) :
        qubit.space →ₗ[ℂ] qubit.space)
      = ampDampChannel qb γ (X : qubit.space →ₗ[ℂ] qubit.space) := by
  rw [ContinuousLinearMap.krausSumₗ_apply, Fin.sum_univ_two]
  simp only [adKraus, Matrix.cons_val_zero, Matrix.cons_val_one, ampDampChannel]
  push_cast
  -- `LinearMap.adjoint A` and `↑(adjoint A.toContinuousLinearMap)` agree definitionally
  -- (`LinearMap.adjoint_eq_toCLM_adjoint` is `rfl`).
  rfl

end Wilde.Ch24
