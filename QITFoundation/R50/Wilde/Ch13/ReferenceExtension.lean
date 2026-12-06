import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Core.TensorChannelRef

/-! Identity reference extensions as inhabitants of the Chapter 13 tensor-channel
predicate. Ported from the Apache-2.0 formalization of Wilde's text by the same author. -/

namespace Wilde.Ch13

open AxQM

universe u

/-- Every channel admits an extension acting as the identity on an arbitrary
reference, packaged as `IsTensorChannel` (Wilde, Chapter 13). -/
theorem exists_isTensorChannel_of_isChannel {A : QSystem.{u}} (R : QSystem.{u})
    {M : State A → State A} (hM : IsChannel M) :
    ∃ NRA : State (R ⊗ A) → State (R ⊗ A),
      IsTensorChannel (id : State R → State R) M NRA := by
  obtain ⟨NRA, hch, htm⟩ := Wilde.Core.exists_ampliation_of_isChannel R hM
  exact ⟨NRA, hch, fun ρ σ => htm ρ σ⟩

end Wilde.Ch13
