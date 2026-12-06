/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Mathlib.VonNeumannEntropy
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import AxQM.Core.ConditionalEntropy
import AxQM.Postulates.API.Entropy
import AxQM.Postulates.API.EntropyComposite
import AxQM.Postulates.API.EntropyEvolution
import AxQM.Postulates.API.EntropySpectral
import AxQM.Postulates.API.MutualInformation

/-!
# Entropies of states

State-level entropies, on AxQMLib's `AxQM.State`:

* `AxQM.State.vonNeumannEntropy`: `S(ρ) = -Tr ρ log ρ` (Wilde, Definition 11.1.1);
* `AxQM.State.condVonNeumannEntropy`: `H(A|B) = H(AB) - H(B)` (Wilde, Definition 11.4.1);
* `AxQM.State.vonNeumannMutualInfo`: `I(A;B) = H(A) + H(B) - H(AB)` (Wilde,
  Definition 11.6.1).

and their basic laws: nonnegativity and the `log d` bound of `S`, invariance under a change of
description and under unitary evolution, additivity on product states, and the value `0` on pure
states. Every proof is the operator-level lemma of `QITFoundation.Mathlib.VonNeumannEntropy` at the
state's density operator.

**Units.** All entropies here are in nats (natural logarithm), as AxQMLib's statements require
(`vonNeumannEntropy_le_log_finrank` bounds by `Real.log`). Wilde and Nielsen & Chuang use bits; a value
in bits is the value here divided by `Real.log 2` (`docs/OWNER-DECISIONS.md` D15).
-/

open scoped TensorProduct

namespace AxQM

variable {S T : QSystem} {ι : Type*} [Fintype ι]

-- provenance: Wilde Def. 11.4.1 with Property 11.2.1 (H(A|B) = H(A) on a product state).
/-- On a product state, conditioning does not change the entropy: `H(A|B) = H(A)`. -/
theorem State.condVonNeumannEntropy_tmul (ρ : State S) (σ : State T) :
    (ρ.tmul σ).condVonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [State.condVonNeumannEntropy_def, State.vonNeumannEntropy_tmul, State.reducedRight_tmul]
  ring

-- provenance: Wilde Def. 11.6.1 with Property 11.2.1 (a product state has zero mutual information).
/-- A product state has zero mutual information. -/
theorem State.vonNeumannMutualInfo_tmul (ρ : State S) (σ : State T) :
    (ρ.tmul σ).vonNeumannMutualInfo = 0 := by
  rw [State.vonNeumannMutualInfo_def, State.vonNeumannEntropy_tmul, State.reducedLeft_tmul,
    State.reducedRight_tmul]
  ring

end AxQM
