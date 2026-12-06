import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import QITFoundation.R50.QA.NC.Ch12.Exercise12_15

/-! # Dilated pure coherent information at an arbitrary reference

Ported from the Apache-2.0 upstream-Wilde source supplied in the lane packet.

    I(R⟩B)_{(id_R ⊗ N) φ} = I_c(Tr_R φ, N)      for pure `φ` on `R ⊗ B`, `N` given by `(U, ω)`.

Both entropies are read off ONE pure state, the joint dilation `φ.dilatedJoint U ω` on
`(R ⊗ B) ⊗ C`, which keeps the environment. Its two marginals are the channel output
(`State.reducedLeft_dilatedJoint`) and the environment state (`State.reducedRight_dilatedJoint`),
and its purity makes their entropies equal
(`PureState.vonNeumannEntropy_reducedLeft_eq_reducedRight`). N&C §12.4.1 (`S(ρ, E) = S(E′)`,
`State.entropyExchange_eq_vonNeumannEntropy_dilationEnv`) then turns the environment entropy into
the entropy exchange in `State.coherentInfo`. No purification uniqueness enters, so the reference
`R` need not be a copy of `B` (Wilde §24.5 uses `R = Q ≠ S^{⊗n}`).
-/

namespace Wilde.Core

open AxQM

/-- **The coherent information of a dilated pure state depends on the input only through its system
marginal, at an arbitrary reference.**

For pure `φ` on `R ⊗ B` and a channel on `B` given by the dilation `(U, ω)`,
`I(R⟩B)_{φ.dilatedChannelOnRight U ω} = I_c(φ.toState.reducedRight, (U, ω))`. -/
theorem coherentInfoOfState_dilatedChannelOnRight_pure {R B C : QSystem} (φ : PureState (R ⊗ B))
    (U : Evolution (B ⊗ C)) (ω : PureState C) :
    (φ.toState.dilatedChannelOnRight U ω).coherentInfoOfState
      = (φ.toState.reducedRight).coherentInfo U ω := by
  have hpure := PureState.vonNeumannEntropy_reducedLeft_eq_reducedRight (φ.dilatedJoint U ω)
  rw [PureState.dilatedJoint_toState, State.reducedLeft_dilatedJoint,
    State.reducedRight_dilatedJoint] at hpure
  rw [State.coherentInfoOfState_def, hpure, State.reducedRight_dilatedChannelOnRight,
    State.coherentInfo, State.entropyExchange_eq_vonNeumannEntropy_dilationEnv]

end Wilde.Core
