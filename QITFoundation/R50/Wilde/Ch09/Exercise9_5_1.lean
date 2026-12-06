/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import QITFoundation.R50.Wilde.Ch09.Definition9_5_1
import QITFoundation.R50.Wilde.Ch09.Theorem9_5_1
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo

/-!
# Entanglement fidelity as a function of the input state

Define Wilde's `F_e(ρ, N)` at the canonical purification. The purification
independence theorem ensures agreement with any purification of the same state.
-/

namespace Wilde.Ch09

open AxQM Wilde.Core

variable {S : QSystem}

/-- Wilde's `F_e(ρ, N)`, evaluated at the canonical purification of `ρ`. -/
noncomputable def entanglementFidelity (N : State S → State S) (hN : IsChannelTo N)
    (ρ : State S) : ℝ :=
  entanglementFidelityAt N hN ρ.purify

/-- Entanglement fidelity agrees with its value at any purification of `ρ`,
regardless of the reference system. -/
theorem entanglementFidelity_eq_at {R : QSystem} (N : State S → State S)
    (hN : IsChannelTo N) (ρ : State S) (ψ : PureState (S ⊗ R))
    (hψ : ψ.toState.reducedLeft = ρ) :
    entanglementFidelity N hN ρ = entanglementFidelityAt N hN ψ :=
  (entanglementFidelityAt_congr_of_reducedLeft_eq N hN ψ ρ.purify
    (by rw [hψ, ρ.purify_reducedLeft_eq])).symm

end Wilde.Ch09
