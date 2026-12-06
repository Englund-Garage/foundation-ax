import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import AxQM.Postulates.API.CompositeState
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.StateSpace
import AxQM.Postulates.API.QuantumChannel
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1

/-!
# Nonnegativity of channel coherent information

Wilde, Quantum Information Theory (2nd ed.), Property 13.5.1.
Ported from the Apache-2.0 formalization of Wilde's text by the same author.
-/

namespace Wilde.Ch13

open AxQM

variable {A : QSystem}

/-- A product pure input has coherent information zero after the reference extension. -/
theorem coherentInfoOfState_tmul_pure_eq_zero {N : State A → State A}
    {NA : State (A ⊗ A) → State (A ⊗ A)} (hNA : IsTensorChannel id N NA) (ψ : PureState A) :
    (NA (ψ ⊗ ψ).toState).coherentInfoOfState = 0 := by
  have h2 := hNA.2 ψ.toState ψ.toState
  simp only [id] at h2
  rw [PureState.toState_tmul, h2, State.coherentInfoOfState_def, State.reducedRight_tmul,
    State.vonNeumannEntropy_tmul, PureState.vonNeumannEntropy_toState_eq_zero]
  ring

/-- Wilde Property 13.5.1: channel coherent information is nonnegative. -/
theorem property13_5_1 [Nonempty (PureState A)] {N : State A → State A}
    {NA : State (A ⊗ A) → State (A ⊗ A)} (hNA : IsTensorChannel id N NA) :
    0 ≤ channelCoherentInfo NA := by
  obtain ⟨ψ⟩ := ‹Nonempty (PureState A)›
  exact (coherentInfoOfState_tmul_pure_eq_zero hNA ψ).symm.le.trans
    (le_channelCoherentInfo NA (ψ ⊗ ψ))

end Wilde.Ch13
