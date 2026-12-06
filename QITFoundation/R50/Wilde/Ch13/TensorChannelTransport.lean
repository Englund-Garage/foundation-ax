import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Core.Coding.ChannelTransport
import QITFoundation.R50.Wilde.Core.Coding.TensorPowerSplit
import QITFoundation.R50.QA.Postulates.API.SystemIsoCongrTmul

/-! # Tensor-channel transport and block splits

Ported from the Wilde formalization (Apache-2.0), Chapter 13 support for §13.3.
The block split reuses the state-level tensor-power split already in the shared tier.
-/

namespace Wilde.Ch13

open AxQM Wilde.Core.Coding
open scoped TensorProduct

/-- Transporting a reference extension along `e ⊗ e` transports its channel factor. -/
theorem isTensorChannel_id_transportMap {A A' : QSystem} (e : A ≃ₛ A')
    {N : State A → State A} {NA : State (A ⊗ A) → State (A ⊗ A)}
    (hNA : Wilde.Ch13.IsTensorChannel id N NA) :
    Wilde.Ch13.IsTensorChannel id (transportMap e N)
      (transportMap (QSystem.Iso.tmul e e) NA) := by
  refine ⟨isChannel_transportMap _ hNA.1, fun ρ σ => ?_⟩
  simp only [transportMap_apply, QSystem.Iso.tmul_symm, State.congr_tmul, hNA.2, id,
    State.congr_congr_symm]

/-- The transported `(m+n)`-use channel acts blockwise on arbitrary product block states. -/
def BlockSplits {S : QSystem} (E : State S → State S) (hE : IsChannel E) : Prop :=
  ∀ m n : ℕ, Wilde.Ch13.IsTensorChannel (blockChannel E hE m) (blockChannel E hE n)
    (transportMap (QSystem.tensorPowAdd S m n) (blockChannel E hE (m + n)))

/-- Every channel's tensor-power tower splits across `tensorPowAdd`. -/
theorem blockSplits {S : QSystem} (E : State S → State S) (hE : IsChannel E) :
    BlockSplits E hE := by
  intro m n
  exact ⟨isChannel_transportMap _ (isChannel_blockChannel hE (m + n)),
    fun ρ σ => blockChannel_tensorPowAdd_congr hE m n ρ σ⟩

end Wilde.Ch13
