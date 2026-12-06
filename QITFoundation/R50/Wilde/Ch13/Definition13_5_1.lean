import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Coherent information of a quantum channel

Wilde, Quantum Information Theory (2nd ed.), Definition 13.5.1.
The presented reference extension acts on pure inputs on `A ⊗ A`.
-/

namespace Wilde.Ch13

open AxQM

variable {A : QSystem}

/-- The output coherent informations of the reference extension over all pure inputs. -/
noncomputable def channelCoherentInfoSet (NA : State (A ⊗ A) → State (A ⊗ A)) : Set ℝ :=
  Set.range fun φ : PureState (A ⊗ A) => (NA φ.toState).coherentInfoOfState

/-- Wilde Definition 13.5.1: the supremum of pure-input coherent informations. -/
noncomputable def channelCoherentInfo (NA : State (A ⊗ A) → State (A ⊗ A)) : ℝ :=
  sSup (channelCoherentInfoSet NA)

/-- The output marginal entropy bounds every candidate by the log output dimension. -/
theorem channelCoherentInfoSet_bddAbove (NA : State (A ⊗ A) → State (A ⊗ A)) :
    BddAbove (channelCoherentInfoSet NA) := by
  refine ⟨Real.log (Module.finrank ℂ A.space : ℝ), ?_⟩
  rintro x ⟨φ, rfl⟩
  dsimp only
  rw [State.coherentInfoOfState_def]
  have h1 := State.vonNeumannEntropy_le_log_finrank (NA φ.toState).reducedRight
  have h2 := State.vonNeumannEntropy_nonneg (NA φ.toState)
  linarith

/-- Every pure input's coherent information is at most the channel coherent information. -/
theorem le_channelCoherentInfo (NA : State (A ⊗ A) → State (A ⊗ A))
    (φ : PureState (A ⊗ A)) :
    (NA φ.toState).coherentInfoOfState ≤ channelCoherentInfo NA :=
  le_csSup (channelCoherentInfoSet_bddAbove NA) ⟨φ, rfl⟩

end Wilde.Ch13
