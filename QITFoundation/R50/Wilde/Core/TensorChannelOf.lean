import QITFoundation.R50.Wilde.Core.Coding.ChannelOnLeft
import QITFoundation.R50.Wilde.Core.Coding.ChannelOnRight
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo

/-! The tensor product of two channels, as a construction. Ported from the Wilde formalization (Apache-2.0);
see Nielsen–Chuang §8.2.

Elsewhere the tensor of two channels is a hypothesis (`IsTensorChannel N M NM`: a supplied `NM`
acting as `N ρ ⊗ M σ` on product states). That fails when the factors are existentially bound, as
for the degrading map inside `IsDegradable`: proving a tensor-product channel degradable requires
exhibiting the tensor of the two degrading maps, which the caller cannot name.

`f ⊗ g = (f ⊗ id) ∘ (id ⊗ g)`, and both halves exist (`Coding.channelOnLeft`,
`Coding.channelOnRight`); `IsChannelTo.comp` closes the channel property and the two `_tmul`
lemmas compose. The Kraus families are chosen, so the value is pinned by `tensorChannelOf_tmul`,
`(f ⊗ g)(ρ ⊗ σ) = f(ρ) ⊗ g(σ)`; the construction also has a definite value on entangled inputs.
-/

namespace Wilde.Core

open AxQM
open scoped TensorProduct

noncomputable section

variable {A B C D : QSystem}

/-- **The tensor product `f ⊗ g` of two channels between systems**, as a map on states:
first `id_A ⊗ g`, then `f ⊗ id_D`. -/
def tensorChannelOf (f : State A → State C) (hf : IsChannelTo f)
    (g : State B → State D) (hg : IsChannelTo g) : State (A ⊗ B) → State (C ⊗ D) :=
  fun ρ => Coding.channelOnLeft f hf (Coding.channelOnRight g hg ρ)

/-- `f ⊗ g` is a channel: a composite of two channels. -/
theorem isChannelTo_tensorChannelOf (f : State A → State C) (hf : IsChannelTo f)
    (g : State B → State D) (hg : IsChannelTo g) :
    IsChannelTo (tensorChannelOf f hf g hg) := by
  unfold tensorChannelOf
  exact IsChannelTo.comp (Coding.isChannelTo_channelOnRight g hg)
    (Coding.isChannelTo_channelOnLeft f hf)

/-- **What pins the construction**: `(f ⊗ g)(ρ ⊗ σ) = f(ρ) ⊗ g(σ)`. -/
theorem tensorChannelOf_tmul (f : State A → State C) (hf : IsChannelTo f)
    (g : State B → State D) (hg : IsChannelTo g) (ρ : State A) (σ : State B) :
    tensorChannelOf f hf g hg (ρ.tmul σ) = (f ρ).tmul (g σ) := by
  unfold tensorChannelOf
  rw [Coding.channelOnRight_tmul, Coding.channelOnLeft_tmul]

end

end Wilde.Core
