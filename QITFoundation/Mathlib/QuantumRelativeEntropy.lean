/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import QITFoundation.Mathlib.VonNeumannEntropy
import ToMathlib.Analysis.InnerProductSpace.Positive
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy

/-!
# The quantum relative entropy and the support condition

`D(ρ ‖ σ) = Tr ρ log ρ - Tr ρ log σ` (Wilde, Definition 11.8.2, eq. (11.106); Nielsen & Chuang
eq. (11.50)), with `log` applied by the continuous functional calculus and `log 0 = 0`, written in
the order `Tr((log ρ) ρ) - Tr((log σ) ρ)` (Wilde Def. 11.8.2). In nats.

**Scalars.** The definition is stated over `RCLike 𝕜`, with the real continuous functional calculus of
`E →L[𝕜] E` taken as instance hypotheses. Over
`ℂ` these instances are found by Mathlib. The theorems below are over `ℂ`.

**Off the support.** The textbook value is `+∞` when `supp ρ ⊄ supp σ`. This real-valued form gives
a finite number there, which can even be negative: `D(I/2 ‖ |0⟩⟨0|) = -log 2`
(`QITFoundation/Test/CheatChecks.lean`). Theorems about `D` therefore carry the support condition
`HasSupportLE` as a hypothesis (ruling `R-relent-junk`, `docs/OWNER-DECISIONS.md` D13).

## Main definitions

* `ContinuousLinearMap.HasSupportLE ρ σ`: `ker σ ≤ ker ρ`, which implies `supp ρ ⊆ supp σ` with
  `supp = ker^⊥` (Wilde, Definition 11.8.1, eq. (11.104)), and is equivalent to it in a complete space.
* `ContinuousLinearMap.quantumRelativeEntropy ρ σ`.

## Main results

* `quantumRelativeEntropy_self`: `D(ρ ‖ ρ) = 0`.
* `quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub`: `D(ρ ‖ σ) = -S(ρ) - re Tr((log σ) ρ)`.
* `quantumRelativeEntropy_conjStarAlgEquiv`: invariance under a change of description `e (·) e⁻¹`
  (Wilde, Exercise 11.8.6).

Klein's inequality `D(ρ ‖ σ) ≥ 0` under `HasSupportLE` is in `QITFoundation.Mathlib.Klein`.
-/

open scoped Topology
open scoped InnerProductSpace TensorProduct
open InnerProductSpace

namespace ContinuousLinearMap

section Support

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]

-- provenance: Wilde Def. 11.8.1 (reflexivity of ⊆).
theorem HasSupportLE.refl (A : E →L[𝕜] E) : A.HasSupportLE A := le_rfl

end Support

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint]

-- The frame's binders are restated verbatim; theorems that do not use all of them (for example
-- `[FiniteDimensional 𝕜 E]` or the `IsScalarTower` hypothesis) still carry them, so the
-- unused-section-variable linter is switched off for each such theorem (`set_option … in`).
-- The statements are over `RCLike 𝕜`, but only in their statements: at `𝕜 = ℝ` upstream Mathlib supplies
-- no `ContinuousFunctionalCalculus ℝ (E →L[ℝ] E) IsSelfAdjoint` instance (checked at `d13f23b`), so every
-- use of the relative entropy in this repository is at `𝕜 = ℂ`.

end RCLike

section Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E]

-- provenance: Wilde Def. 11.8.2 with eq. (11.1); the operator form of the state-level statement
-- AxQM.State.quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub.
/-- `D(ρ ‖ σ) = -S(ρ) - re Tr((log σ) ρ)` for a density operator `ρ`. -/
theorem quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub {ρ : E →L[ℂ] E} (hρ : ρ.IsDensityOp)
    (σ : E →L[ℂ] E) :
    quantumRelativeEntropy ρ σ = -ρ.vonNeumannEntropy -
      RCLike.re (LinearMap.trace ℂ E ((cfc Real.log σ).toLinearMap ∘ₗ ρ.toLinearMap)) := by
  rw [quantumRelativeEntropy_def, hρ.re_trace_cfc_log_self_eq_neg_vonNeumannEntropy]

section ConjCFC

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

-- provenance: N&C §2.1.8 (operator functions commute with unitary conjugation); Mathlib's
-- StarAlgHomClass.map_cfc.
/-- The functional calculus commutes with a change of description `e (·) e⁻¹`. -/
theorem cfc_conjStarAlgEquiv (e : E ≃ₗᵢ[ℂ] F) (f : ℝ → ℝ) (A : E →L[ℂ] E) :
    cfc f (e.conjStarAlgEquiv A) = e.conjStarAlgEquiv (cfc f A) := by
  by_cases hA : IsSelfAdjoint A
  · have hcont : Continuous (e.conjStarAlgEquiv : (E →L[ℂ] E) → (F →L[ℂ] F)) :=
      LinearMap.continuous_of_finiteDimensional
        (e.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv.toLinearMap)
    exact (StarAlgHomClass.map_cfc e.conjStarAlgEquiv f A
      (A.finite_real_spectrum.continuousOn _) hcont hA (hA.map _)).symm
  · have hA' : ¬ IsSelfAdjoint (e.conjStarAlgEquiv A) := fun h =>
      hA (by
        have := IsSelfAdjoint.map e.conjStarAlgEquiv.symm h
        rwa [StarAlgEquiv.symm_apply_apply] at this)
    rw [cfc_apply_of_not_predicate _ hA, cfc_apply_of_not_predicate _ hA', map_zero]

end ConjCFC

section ConjInvariance

variable [IsScalarTower ℝ ℂ (E →L[ℂ] E)]

end ConjInvariance

end Complex

section AbstractConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] [IsScalarTower ℝ ℂ (E →L[ℂ] E)]

end AbstractConvexity

section SupportCondition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

end SupportCondition

end ContinuousLinearMap
