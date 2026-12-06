/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.API.Entropy
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.API.PureMarginalEntropy
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.Evolution
import AxQM.Postulates.API.SubadditivityReformulations
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.API.LeftCommMarginal
import AxQM.Postulates.API.ReducedStateLeftBlock
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import QITFoundation.R50.QA.Postulates.API.ReducedStateReshape

/-!
# Wilde Exercise 11.5.3 — duality of the conditional entropy

Source passage: `wilde-ch11-quantum-information-and-entropy.tex` (Exercise 11.5.3,
`ex-qie:other-coh-info`).

> [Duality of Conditional Entropy] Show that `−H(A|B)_ρ = I(A⟩B)_ρ = H(A|E)_ψ` for the purification
> in the above exercise.

"The above exercise" is 11.5.2: `ψ` purifies `ρ_AB` to an environment `E`. Here `ψ` is taken on
`A ⊗ (B ⊗ E)` and both `ρ_AB` and the `{A,E}` marginal are *defined as its marginals*, which is that
setup.

The first equality `−H(A|B)_ρ = I(A⟩B)_ρ` is definitional (the coherent information is defined as
`−H(A|B)`); `condEntropy_duality` is the content, `−H(A|B)_ρ = H(A|E)_ψ`.

## How the equality goes

Expanding both sides by `State.condVonNeumannEntropy_def` leaves `H(B) − H(AB) = H(AE) − H(E)`,
which needs two pure-state complementarities and two marginal identifications:

| step | via |
|---|---|
| `H(AB) = H(E)` | complementarity across the `(AB)\|E` cut, i.e. on `ψ` regrouped by `assoc` |
| `H(AE) = H(B)` | complementarity across the `(AE)\|B` cut, i.e. on `ψ` regrouped by `leftComm` |
| the `B` marginal two ways | `State.reducedRight_reducedLeft_congr_assoc` and `State.reducedLeft_congr_leftComm` — **both** land on `ψ.reducedRight.reducedLeft` |
| the `E` marginal two ways | tracing `B then A` versus `A then B`; peel `leftComm` into `assoc ∘ (comm ⊗ refl) ∘ assoc.symm` and use `State.reducedRight_reducedRight_congr_assoc_symm`, `State.reducedRight_congr_tmul_refl`, `State.reducedRight_congr_assoc` |

The complementarity step is Nielsen & Chuang Theorem 11.8(3) (Wilde Exercise 11.5.2): the two
marginals of a bipartite pure state have equal entropy.
-/

open AxQM

noncomputable section

namespace Wilde.Ch11

variable {A B E : QSystem}

/-- **Wilde Exercise 11.5.3, the content**: for a purification `ψ` on `A ⊗ (B ⊗ E)`,

`−H(A|B)_ρ = I(A⟩B)_ρ = H(A|E)_ψ`,

where `ρ` is the `{A,B}` marginal and the right-hand side is the conditional entropy of the `{A,E}`
marginal (the first equality is the definition of the coherent information). -/
theorem condEntropy_duality (ψ : PureState (A ⊗ (B ⊗ E))) :
    -((ψ.toState.congr (QSystem.assoc A B E)).reducedLeft).condVonNeumannEntropy
      = ((ψ.toState.congr (QSystem.Iso.leftComm A B E)).reducedRight).condVonNeumannEntropy := by
  rw [State.condVonNeumannEntropy_def, State.condVonNeumannEntropy_def]
  -- `H(AB) = H(E)`: complementarity across the `(AB)|E` cut.
  have h1 : ((ψ.toState.congr (QSystem.assoc A B E)).reducedLeft).vonNeumannEntropy
      = ((ψ.toState.congr (QSystem.assoc A B E)).reducedRight).vonNeumannEntropy := by
    have := PureState.vonNeumannEntropy_reducedLeft_eq_reducedRight
      (ψ.congr (QSystem.assoc A B E))
    rwa [PureState.congr_toState] at this
  -- `H(AE) = H(B)`: complementarity across the `(AE)|B` cut.
  have h2 : ((ψ.toState.congr (QSystem.Iso.leftComm A B E)).reducedRight).vonNeumannEntropy
      = ((ψ.toState.congr (QSystem.Iso.leftComm A B E)).reducedLeft).vonNeumannEntropy := by
    have := PureState.vonNeumannEntropy_reducedLeft_eq_reducedRight
      (ψ.congr (QSystem.Iso.leftComm A B E))
    rw [PureState.congr_toState] at this
    exact this.symm
  -- The `B` marginal reached two ways — both are `ψ.reducedRight.reducedLeft`.
  have h3 : ((ψ.toState.congr (QSystem.assoc A B E)).reducedLeft).reducedRight
      = (ψ.toState.congr (QSystem.Iso.leftComm A B E)).reducedLeft := by
    rw [State.reducedRight_reducedLeft_congr_assoc, State.reducedLeft_congr_leftComm]
  -- The `E` marginal reached two ways: trace `B then A` versus `A then B`. Peel `leftComm` into
  -- `assoc ∘ (comm ⊗ refl) ∘ assoc.symm` and use the three right-marginal lemmas.
  have h4 : ((ψ.toState.congr (QSystem.Iso.leftComm A B E)).reducedRight).reducedRight
      = (ψ.toState.congr (QSystem.assoc A B E)).reducedRight := by
    rw [State.reducedRight_congr_assoc, QSystem.Iso.leftComm, State.congr_trans,
      State.congr_trans, State.reducedRight_reducedRight_congr_assoc_symm,
      State.reducedRight_congr_tmul_refl, State.reducedRight_congr_assoc]
  rw [h1, h2, h3, h4]
  ring

end Wilde.Ch11
