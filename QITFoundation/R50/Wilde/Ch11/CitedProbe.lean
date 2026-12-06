/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.API.EntropyConcavity
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25

/-!
# Citation evidence for chapter 11 §11.1 — concavity of the von Neumann entropy

Ported from the Wilde formalization (Apache-2.0). **This file is evidence, not mathematics.** The declaration
states the item — Wilde's objects, Wilde's hypotheses — and closes it by the upstream name.

| Wilde item | declaration here | upstream | fidelity |
|---|---|---|---|
| Property 11.1.4 [Concavity] | `entropy_concave` | `State.sum_mul_vonNeumannEntropy_le_vonNeumannEntropy_mix'` | exact |

Nats throughout; Wilde's base-2 logarithm is a rescale by `ln 2` that touches no inequality here.
-/

namespace Wilde.Ch11.Cited

open AxQM

/-- **Wilde Property 11.1.4 [Concavity]** (`prop-qie:concavity`): `H(ρ) ≥ ∑ₓ p_X(x) H(ρₓ)` for
`ρ ≡ ∑ₓ p_X(x) ρₓ`, `p_X` a probability distribution (zeros allowed) on a finite alphabet. -/
theorem entropy_concave {S : QSystem} {X : Type*} [Fintype X] (pX : X → ℝ)
    (hp : ∀ x, 0 ≤ pX x) (hsum : ∑ x, pX x = 1) (ρx : X → State S) :
    (State.mix pX hp hsum ρx).vonNeumannEntropy ≥ ∑ x, pX x * (ρx x).vonNeumannEntropy :=
  State.sum_mul_vonNeumannEntropy_le_vonNeumannEntropy_mix' pX hp hsum ρx

end Wilde.Ch11.Cited
