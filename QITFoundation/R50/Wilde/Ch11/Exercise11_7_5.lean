/-
BLOCKED: The imported Exercise11_25 theorem supplies the required inequality
through relative-entropy monotonicity, not the original's required SSA derivation.
The wrapper below preserves the exact original statement and proof, but does not
certify that derivation requirement.

Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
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

/-! # Wilde Exercise 11.7.5: concavity of conditional quantum entropy

This wrapper reuses the local Nielsen–Chuang Exercise 11.25 theorem.
That theorem currently proves the inequality using relative-entropy monotonicity;
this wrapper does not assert the SSA proof route described in the original source.
-/

namespace Wilde.Ch11

open AxQM

/-- **Wilde Exercise 11.7.5** (`ex-qie:concavity-cond-ent`): conditional quantum
entropy is concave for arbitrary finite ensembles of bipartite states. -/
theorem condEntropy_concave {A B : QSystem} {𝒳 : Type*} [Fintype 𝒳] (p : 𝒳 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (ρ : 𝒳 → State (A ⊗ B)) :
    ∑ x, p x * (ρ x).condVonNeumannEntropy
      ≤ (State.mix p hp hsum ρ).condVonNeumannEntropy :=
  State.condVonNeumannEntropy_concave p hp hsum ρ

end Wilde.Ch11
