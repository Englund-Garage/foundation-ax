import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import AxQM.NC.Ch11.Theorem11_15
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.NC.Ch12.CoherentInformation
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.ReferencePurification
import AxQM.Postulates.API.ReducedStateComm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Core.DilatedChannelRename
import QITFoundation.R50.Wilde.Core.RefPurifyTransport

/-!
# Wilde Exercise 13.5.1: the upper-bound direction

Wilde, Quantum Information Theory (2nd ed.), Chapter 13, §13.5.
Every input coherent information is attained by its copy-reference purification.
-/

namespace Wilde.Ch13

open AxQM

variable {A : QSystem}

/-- Input coherent informations are bounded above by the log input dimension. -/
theorem coherentInfoRange_bddAbove {E : QSystem} (U : Evolution (A ⊗ E))
    (ω : PureState E) :
    BddAbove (Set.range fun ρ : State A => ρ.coherentInfo U ω) := by
  refine ⟨Real.log (Module.finrank ℂ A.space : ℝ), ?_⟩
  rintro x ⟨ρ, rfl⟩
  exact (State.coherentInfo_le_vonNeumannEntropy ρ U ω).trans
    (State.vonNeumannEntropy_le_log_finrank ρ)

/-- Wilde Exercise 13.5.1, the `≤` half, for a presented reference extension. -/
theorem exercise13_5_1_le [Nonempty (State A)] {E : QSystem}
    {NA : State (A ⊗ A) → State (A ⊗ A)}
    (U : Evolution (A ⊗ E)) (ω : PureState E)
    (hdil : ∀ σ : State (A ⊗ A), NA σ = σ.dilatedChannelOnRight U ω) :
    sSup (Set.range fun ρ : State A => ρ.coherentInfo U ω) ≤ channelCoherentInfo NA := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro x ⟨ρ, rfl⟩
  have h := le_channelCoherentInfo NA (Wilde.Core.refPurifyOn ρ)
  rw [hdil, State.coherentInfoOfState_def, State.reducedRight_dilatedChannelOnRight,
    Wilde.Core.refPurifyOn_reducedRight,
    Wilde.Core.vonNeumannEntropy_dilatedChannelOnRight_refPurifyOn ρ U ω] at h
  show ρ.coherentInfo U ω ≤ _
  unfold State.coherentInfo State.entropyExchange
  exact h

end Wilde.Ch13
