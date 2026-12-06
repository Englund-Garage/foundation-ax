/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps

/-!
# Wilde Definition 4.3.2 — separable states

A bipartite density operator is separable when it is a finite probability mixture
of products of pure-state density operators. The finite index type is arbitrary,
so subsequent constructions can use product, sum, or dependent sum indices.
-/

open AxQM
open scoped TensorProduct

noncomputable section

namespace Wilde.Ch04

/-- **Wilde Definition 4.3.2**: a bipartite state is separable if it is a
probability mixture of product pure states. -/
def IsSeparableState {S T : QSystem} (σ : State (S ⊗ T)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (ψ : ι → PureState S) (φ : ι → PureState T),
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
      σ.op = ∑ x, (p x : ℂ) • TensorProduct.mapL (ψ x).toState.op (φ x).toState.op

end Wilde.Ch04
