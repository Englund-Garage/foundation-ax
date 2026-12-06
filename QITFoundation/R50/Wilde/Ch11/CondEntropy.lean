/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.QA.NC.Ch11.Subadditivity

/-!
# Chapter 11 §11.4 — the conditional quantum entropy

**Evidence, not mathematics.** Each declaration states **the item** (Wilde's objects and
hypotheses) and closes it by citing upstream name(s). This file proves nothing that the corpus
does not already prove, and it needs no bridge lemma.

## Coverage and fidelity

| Wilde item | declaration here | upstream | fidelity |
|---|---|---|---|
| Definition 11.4.1 `H(A\|B) ≡ H(AB) − H(B)` | `condEntropy_def` | `State.condVonNeumannEntropy_def` | exact |
| Theorem 11.4.1 [Conditioning Does Not Increase Entropy] | `condEntropy_le_reducedLeft` | `State.vonNeumannEntropy_le_reducedLeft_add_reducedRight` | exact |

## Conventions and what is NOT claimed

* All entropies are in nats. Wilde uses base-2 logarithms, which differ only by a factor of
  `ln 2`. That rescaling changes no inequality and no identity here.
* The corpus conditions on the **right** tensor factor: `State.condVonNeumannEntropy` on
  `State (A ⊗ B)` is `S(AB) − S(B)`. So `A` is the conditioned system and `B` the conditioning
  one, exactly as in Wilde's `H(A|B)`.
* For a bipartite `ρ_AB`, Wilde's `H(A)_ρ` is the entropy of the marginal `ρ_A`, which is
  `ρ.reducedLeft.vonNeumannEntropy` (`reducedLeft` traces out the right factor).
* **Hazard: the two marginal names say which factor survives, not which one is traced out.**
  `State.reducedLeft : State (S ⊗ T) → State S` traces out `T` (a `partialTraceRight`), and
  `State.reducedRight` traces out `S` (a `partialTraceLeft`); see
  `QITFoundation/Postulates/PartialTrace.lean`. Swapping them would go unnoticed on every state
  with `H(A) = H(B)`, which includes every pure state and every maximally entangled one.
* **`condEntropy_def` carries a name binding, not a proof.** The upstream
  `condVonNeumannEntropy_def` holds by `rfl` and this wrapper repeats it verbatim, so the
  declaration *cannot fail mathematically*. What it contributes is the binding of the corpus
  definition to Wilde's `H(A|B)` under Wilde's reading. No upstream declaration states the item in
  Wilde's terms.
* Wilde Exercise 11.4.1 (`condEntropy_tmul_ancilla` in the source file) is outside this module's
  work set and is not ported here.
-/

namespace Wilde.Ch11.CondEntropy

open AxQM

/-- **Wilde Definition 11.4.1** (`eq-ie:cond-quantum-entropy`) [Conditional Quantum Entropy]:
for `ρ_AB ∈ D(H_A ⊗ H_B)`, the conditional quantum entropy is the joint entropy minus the
marginal entropy of the conditioning system,
`H(A|B)_ρ ≡ H(AB)_ρ − H(B)_ρ`. -/
theorem condEntropy_def {A B : QSystem} (ρ : State (A ⊗ B)) :
    ρ.condVonNeumannEntropy = ρ.vonNeumannEntropy - ρ.reducedRight.vonNeumannEntropy :=
  State.condVonNeumannEntropy_def ρ

/-- **Wilde Theorem 11.4.1** (`thm-qie:cond-reduce-ent`) [Conditioning Does Not Increase
Entropy]: for a bipartite state `ρ_AB`, the marginal entropy is at least the conditional
entropy, `H(A)_ρ ≥ H(A|B)_ρ`. Conditioning cannot increase entropy, even when the
conditioning system is quantum. The inequality is the corpus' subadditivity
`S(AB) ≤ S(A) + S(B)`; the proof only unfolds Definition 11.4.1 and rearranges. -/
theorem condEntropy_le_reducedLeft {A B : QSystem} (ρ : State (A ⊗ B)) :
    ρ.reducedLeft.vonNeumannEntropy ≥ ρ.condVonNeumannEntropy := by
  have h := State.vonNeumannEntropy_le_reducedLeft_add_reducedRight ρ
  rw [condEntropy_def]
  linarith

end Wilde.Ch11.CondEntropy
