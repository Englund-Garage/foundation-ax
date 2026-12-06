/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.InnerProductSpace.CFC
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.Trace
import QITFoundation.Mathlib.QuantumRelativeEntropy

/-!
# Wilde Exercise 11.8.6 — isometric invariance of quantum relative entropy

This is the real-valued encoding of the isometric invariance equation. It agrees with
Wilde's extended-valued relative entropy on the finite branch, where the support of `ρ`
is contained in the support of `σ`. Outside that branch this theorem equates the encoding's
finite junk values, rather than asserting Wilde's `+∞ = +∞` equation.

The hypotheses here are more general than Wilde's density and positive-semidefinite
hypotheses: self-adjointness suffices for the imported theorem. The isometry need not be
surjective: functional calculus uses `Real.log 0 = 0` on the orthogonal complement of its
range, and trace cyclicity cancels `V.adjoint ∘L V`.
-/

namespace Wilde.Ch11

open ContinuousLinearMap

/-- **Wilde Exercise 11.8.6**: the real-valued quantum relative entropy is invariant under
conjugation by an isometry. The isometry need not be surjective. -/
theorem quantumRelativeEntropy_conj_isometry' {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
    [IsScalarTower ℝ ℂ (E →L[ℂ] E)] [IsScalarTower ℝ ℂ (H →L[ℂ] H)]
    {V : E →L[ℂ] H} (hV : V.adjoint ∘L V = 1) {ρ σ : E →L[ℂ] E}
    (hρ : IsSelfAdjoint ρ) (hσ : IsSelfAdjoint σ) :
    quantumRelativeEntropy (V ∘L ρ ∘L V.adjoint) (V ∘L σ ∘L V.adjoint)
      = quantumRelativeEntropy ρ σ :=
  ContinuousLinearMap.quantumRelativeEntropy_conj_isometry hV hρ hσ

end Wilde.Ch11
