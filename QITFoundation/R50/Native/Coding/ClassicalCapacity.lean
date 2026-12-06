/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native statement layer: channel Holevo information and the operational
unassisted classical capacity on QITFoundation's own `State` / `IsChannel` / `blockChannel`.
Definitions are sorry-free; the HSW direct part is an open statement (see SORRY_BOUNTIES.md; the
converse is proved in `Native/Coding/Converse.lean`).
Literature: Holevo 1998, Schumacher–Westmoreland 1997 (HSW); Wilde, QIT 2nd ed., Ch. 20. -/
import AxQM.Core.HolevoChi
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.API.EntropyJointTheorem
import ToMathlib.Analysis.InnerProductSpace.RankOneProjector
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Core.Coding.TensorPower
import ToMathlib.Analysis.InnerProductSpace.POVM
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Holevo information of a channel and classical capacity (native statements)

* `Native.channelHolevoSet F` : the Holevo χ values of all finite input ensembles pushed through `F`.
* `Native.channelHolevo F`    : their supremum (nats).
* `Native.ClassicalCode`      : an unrestricted `n`-use code: `M` encoded states (entangled across
  the block allowed) and one collective POVM decoder.
* `Native.classicalCapacity`  : supremum of achievable rates (nats per use), average error → 0.

All logarithms are natural (`Real.log`), as in `State.vonNeumannEntropy`.
-/

noncomputable section

namespace Native

open AxQM Wilde.Core.Coding Filter Topology

universe u

variable {S : QSystem.{u}} {T : QSystem}

/-- Holevo χ values `χ({pᵢ, F ρᵢ})` over all finite ensembles `{pᵢ, ρᵢ}` of input states. -/
def channelHolevoSet (F : State T → State T) : Set ℝ :=
  {x | ∃ (k : ℕ) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ρ : Fin k → State T),
    x = State.holevoChi p hp hs (fun i => F (ρ i))}

/-- **Holevo information of a channel**, `χ(F) = sup_{ensembles} χ` (Wilde Def. 13.3.x / §20). -/
def channelHolevo (F : State T → State T) : ℝ := sSup (channelHolevoSet F)

/-- An unrestricted classical code of block length `n` with `M` messages for the channel `E`:
encoded states on `S^{⊗n}` (no product restriction) and a collective POVM decoder. -/
structure ClassicalCode (S : QSystem.{u}) (n M : ℕ) where
  /-- Encoded state of each message. -/
  encoder : Fin M → State (S.tensorPow n)
  /-- Collective decoding POVM on the `n`-use output. -/
  decoder : POVM (Fin M) ℂ (S.tensorPow n).space

/-- Average success probability `(1/M) ∑ₘ Tr(Λₘ E^{⊗n}(ρₘ))`. -/
def ClassicalCode.avgSuccess (E : State S → State S) (hE : IsChannel E) {n M : ℕ}
    (c : ClassicalCode S n M) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m, (LinearMap.trace ℂ _
    ((c.decoder.elements m).comp (blockChannel E hE n (c.encoder m)).op).toLinearMap).re

/-- Average error probability. -/
def ClassicalCode.avgError (E : State S → State S) (hE : IsChannel E) {n M : ℕ}
    (c : ClassicalCode S n M) : ℝ := 1 - c.avgSuccess E hE

/-- A rate `R` (nats/use) is achievable: codes with average error → 0 whose rate
`log M(n) / n` is eventually at least `R - ε` for every `ε > 0` (liminf form). -/
def IsClassicalAchievableRate (E : State S → State S) (hE : IsChannel E) (R : ℝ) : Prop :=
  ∃ (M : ℕ → ℕ) (c : (n : ℕ) → ClassicalCode S n (M n)),
    Tendsto (fun n => (c n).avgError E hE) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, R - ε ≤ Real.log (M n : ℝ) / (n : ℝ)

/-- **Operational unassisted classical capacity** (not a regularized-χ definition). -/
def classicalCapacity (E : State S → State S) (hE : IsChannel E) : ℝ :=
  sSup {R | IsClassicalAchievableRate E hE R}

/-! ## Generic coding theorems -/

/-- HSW direct part: the one-shot Holevo information is achievable (Wilde Thm 20.3.1, `≥`). -/
theorem channelHolevo_le_classicalCapacity (E : State S → State S) (hE : IsChannel E) :
    channelHolevo E ≤ classicalCapacity E hE := by
  sorry

-- `classicalCapacity_le_channelHolevo_of_additive` (HSW converse under additivity) is proved
-- in `Native/Coding/Converse.lean`.

end Native
