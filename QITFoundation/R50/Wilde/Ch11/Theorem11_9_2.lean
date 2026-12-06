/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
import QITFoundation.R50.QA.Postulates.API.Mixture

/-! # Wilde Theorem 11.9.2, statement (5): conditional entropy concavity -/

namespace Wilde.Ch11

open AxQM

/-- Wilde Theorem 11.9.2, statement (5): conditional von Neumann entropy is concave
for arbitrary finite ensembles of bipartite states. -/
theorem condVonNeumannEntropy_concave {A B : QSystem} {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ρ : ι → State (A ⊗ B)) :
    ∑ i, p i * (ρ i).condVonNeumannEntropy
      ≤ (State.mix p hp hsum ρ).condVonNeumannEntropy :=
  State.condVonNeumannEntropy_concave p hp hsum ρ

end Wilde.Ch11
