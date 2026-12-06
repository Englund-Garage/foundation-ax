/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.Complementary

/-!
# Wilde Definition 13.5.2 — degradable quantum channel

Wilde, *Quantum Information Theory* (2nd ed.), Chapter 13, §13.5.

* `IsChannelBetween`: a CPTP map between possibly different systems, an alias for the shared
  `Wilde.Core.IsChannelTo` (a degrading map `B → E` changes systems).
* `IsComplementary`: an alias for the shared `Wilde.Core.IsComplementary` (one dilation
  `(U, ω)` gives `N` on the system and `Nc` on the environment).
* `IsDegradable`: some complementary channel factors through `N` via a degrading channel.

The environment lives in `A`'s universe.
-/

namespace Wilde.Ch13

open AxQM

universe u

variable {A E : QSystem.{u}}

/-- A quantum channel between systems `S → T`: a completely positive, trace-preserving
superoperator realizing `f` on density operators. An `abbrev` for `Wilde.Core.IsChannelTo`, so
the two names denote one definition. -/
abbrev IsChannelBetween {S T : QSystem} (f : State S → State T) : Prop :=
  _root_.Wilde.Core.IsChannelTo f

/-- `Nc : A → E` is complementary to `N : A → A` when one dilation `(U, ω)` on `A ⊗ E` yields
`N` on the system and `Nc` on the environment. An `abbrev` for `Wilde.Core.IsComplementary`. -/
abbrev IsComplementary (N : State A → State A) (Nc : State A → State E) : Prop :=
  _root_.Wilde.Core.IsComplementary N Nc

/-- **Definition 13.5.2** (Degradable Quantum Channel) — Wilde. A quantum channel
$\mathcal{N}_{A'\to B}$ is degradable if there exists a degrading channel $\mathcal{D}_{B\to E}$
such that $\mathcal{N}^c_{A'\to E}(\rho_{A'}) = \mathcal{D}_{B\to E}(\mathcal{N}_{A'\to B}(\rho_{A'}))$
for any input state $\rho_{A'}$, where $\mathcal{N}^c_{A'\to E}$ is a channel complementary to
$\mathcal{N}_{A'\to B}$. -/
def IsDegradable (N : State A → State A) : Prop :=
  ∃ (E : QSystem.{u}) (Nc : State A → State E) (D : State A → State E),
    IsComplementary N Nc ∧ IsChannelBetween D ∧ ∀ ρ : State A, Nc ρ = D (N ρ)

end Wilde.Ch13
