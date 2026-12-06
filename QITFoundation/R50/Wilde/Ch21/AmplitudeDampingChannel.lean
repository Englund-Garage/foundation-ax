/- Port of the supplied upstream-Wilde Apache-2.0 source; Wilde §21.6.
This constructs the amplitude-damping channel, without asserting its capacity formula. -/
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Concrete.AmplitudeDampingChannel
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import AxQM.Postulates.API.Qubit
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Wilde.Ch21

open AxQM ContinuousLinearMap

/-- The computational orthonormal basis of the qubit space. -/
noncomputable def qb : OrthonormalBasis (Fin 2) ℂ qubit.space :=
  EuclideanSpace.basisFun (Fin 2) ℂ

/-- The amplitude-damping Kraus operators, as continuous linear maps. -/
noncomputable def adKraus (γ : ℝ) : Fin 2 → (qubit.space →L[ℂ] qubit.space) :=
  ![LinearMap.toContinuousLinearMap (Concrete.ampDampKrausZero qb γ),
    LinearMap.toContinuousLinearMap (Concrete.ampDampKrausOne qb γ)]

/-- Completeness of the amplitude-damping Kraus family for a probability parameter. -/
theorem adKraus_completeness (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ i, (adjoint (adKraus γ i)).comp (adKraus γ i) = 1 := by
  have h := Concrete.ampDampKraus_completeness qb γ hγ0 hγ1
  apply ContinuousLinearMap.coe_injective
  rw [Fin.sum_univ_two]
  simp only [adKraus, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  simp only [← ContinuousLinearMap.adjoint_toLinearMap]
  exact h

/-- The amplitude-damping channel acting on qubit density operators. -/
noncomputable def ampDampState (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ρ : State qubit) : State qubit where
  op := krausSumₗ (adKraus γ) ρ.op
  isDensity := by
    constructor
    · exact krausSumₗ_isPositive (adKraus γ) ρ.isDensity.isPositive
    · rw [trace_krausSumₗ, adKraus_completeness γ hγ0 hγ1]
      exact ρ.isDensity.trace_eq_one

/-- Amplitude damping is a completely positive, trace-preserving quantum channel. -/
theorem ampDampState_isChannel (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsChannel (ampDampState γ hγ0 hγ1) :=
  isChannel_of_kraus (adKraus γ) (adKraus_completeness γ hγ0 hγ1) (fun _ => rfl)

end Wilde.Ch21
