import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.CondEntropyChannelBetween

/-!
# Coherent information under a channel between systems

Ported from the Apache-2.0 formalization of Wilde's text by the same author.
Coherent information is negative conditional entropy, so its data-processing
inequality follows by reversing the conditional-entropy inequality.
-/

namespace Wilde.Core

open AxQM Wilde.Core.Coding

variable {A B D : QSystem}

/-- Processing the system register by any channel `B → D` cannot raise coherent information
`I(A⟩B)` (Nielsen & Chuang Theorem 12.10; Wilde §11.9). -/
theorem coherentInfoOfState_channelOnConditioner_le
    (g : State B → State D) (hg : IsChannelTo g) (χ : State (A ⊗ B)) :
    (channelOnConditioner g hg χ).coherentInfoOfState ≤ χ.coherentInfoOfState := by
  exact neg_le_neg (condEntropy_le_channelOnConditioner g hg χ)

end Wilde.Core
