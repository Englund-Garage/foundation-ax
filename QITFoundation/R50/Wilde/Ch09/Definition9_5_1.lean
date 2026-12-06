/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Wilde.Core.Coding.ChannelOnLeft
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo

/-!
# Wilde Definition 9.5.1 — entanglement fidelity

The system is the left tensor factor and the reference is the right factor.
For a given purification `ψ`, apply the channel on the system and take its
output's diagonal expectation at `ψ`. Independence of the purification is a
separate theorem, not part of this definition.
-/

namespace Wilde.Ch09

open AxQM Wilde.Core

variable {S R : QSystem}

/-- Wilde's entanglement fidelity at a purification: `⟨ψ|(N ⊗ id)(ψψ*)|ψ⟩`.
The output is a density operator, so its diagonal expectation is real;
`RCLike.re` extracts that real value. -/
noncomputable def entanglementFidelityAt
    (N : State S → State S) (hN : IsChannelTo N) (ψ : PureState (S ⊗ R)) : ℝ :=
  RCLike.re (inner ℂ ψ.vec ((Wilde.Core.Coding.channelOnLeft N hN ψ.toState).op ψ.vec))

/-- Regression guard for the defining diagonal expectation. -/
example (N : State S → State S) (hN : IsChannelTo N) (ψ : PureState (S ⊗ R)) :
    entanglementFidelityAt N hN ψ
      = RCLike.re (inner ℂ ψ.vec ((Wilde.Core.Coding.channelOnLeft N hN ψ.toState).op ψ.vec)) :=
  rfl

end Wilde.Ch09
