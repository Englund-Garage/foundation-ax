import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture

/-! # The identity is a quantum channel

Ported from the Wilde formalization `Wilde/Core/Coding/Code.lean` (Apache-2.0). Only `isChannel_id` is needed
downstream; it is the `IsChannel` witness the code model indexes its one-message non-vacuity code by.
Nielsen & Chuang, Theorem 8.1: the singleton Kraus family `{1}` is complete (`1† 1 = 1`) and its operator
sum `ρ ↦ 1 ρ 1†` is the identity.
-/

namespace Wilde.Core.Coding

open AxQM ContinuousLinearMap

variable {S : QSystem}

/-- **The identity is a quantum channel.** The singleton Kraus family `fun _ : Unit => 1` satisfies the
completeness relation `1† 1 = 1`, and its operator sum fixes every state. -/
theorem isChannel_id : IsChannel (id : State S → State S) := by
  have hone : adjoint (1 : S.space →L[ℂ] S.space) = 1 := by
    rw [← star_eq_adjoint]; exact star_one _
  refine isChannel_of_kraus (fun _ : Unit => (1 : S.space →L[ℂ] S.space)) ?_ (fun ρ => ?_)
  · simp only [Finset.univ_unique, Finset.sum_singleton, hone]
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  · rw [ContinuousLinearMap.krausSumₗ_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, hone]
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    rfl

end Wilde.Core.Coding
