/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Ported from the Wilde formalization `Wilde/Ch11/Exercise11_9_8.lean` (Apache-2.0, ours) onto the QITFoundation
postulate layer and upstream Mathlib.
-/
import QITFoundation.API.Entropy
import AxQM.Postulates.API.CompositeMeasurement
import QITFoundation.Postulates.Measurement
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.API.SquareRootMeasurement
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Wilde Exercise 11.9.8: the objects of the uncertainty principle with quantum memory

Wilde, *Quantum Information Theory* (2nd ed.), §11.9. Theorem 11.9.5 (Uncertainty Principle with
Quantum Memory): Alice and Bob share `ρ_AB`; Alice performs either of the POVMs `{Λ^x}`, `{Γ^z}` on
`A` (at least one rank one); then `H(X|B)_σ + H(Z|B)_τ ≥ log(1/c) + H(A|B)_ρ` with
`σ_XB = ∑ₓ |x⟩⟨x| ⊗ Tr_A[(Λ^x ⊗ I)ρ]`, `τ_ZB` likewise, and `c = max_{x,z} ‖√Λ^x √Γ^z‖²_∞`.
Exercise 11.9.8 asks to derive from it the single-system relation `H(X) + H(Z) ≥ log(1/c) + H(A)_ρ`.

## Main definitions

* `Wilde.Ch11.measuredCQ m ρ : State (qudit r ⊗ B)`: Wilde's post-measurement cq state for a
  measurement `m` on `A`, the Born mixture of the register kets `|x⟩` with the normalised
  post-measurement `B`-marginals. A POVM `{Λ^x}` enters as its square-root measurement
  `Measurement.ofPOVM Λ` (`op x = √Λ^x`, so `Λ^x = M_x† M_x` is the POVM element Wilde measures).
* `Wilde.Ch11.incompat mΛ mΓ = ⨆ x z, ‖√Λ^x √Γ^z‖²`: Wilde's `c` (the operator norm is `‖·‖_∞` on
  a finite-dimensional space).
* `Wilde.Ch11.UncertaintyWithMemory A r : Prop`: the STATEMENT of Theorem 11.9.5 for the system `A`
  and outcome count `r`, quantifying over every memory `B` (in `A`'s universe), state `ρ_AB` and POVM
  pair with `{Γ^z}` rank one. Wilde's "at least one of the two rank one" is taken as "Γ rank one":
  the statement is symmetric under swapping the POVMs.

## Helpers

`Wilde.Ch11.R50Aux.bornProb_nonneg` and `Wilde.Ch11.R50Aux.sum_bornProb_eq_one` (the Born
probabilities form a distribution, Nielsen & Chuang §2.2.3 Postulate 3; Wilde eqs. (4.90), (4.93))
are needed to form the Born mixture. The library's drop-ins of the same content
(`AxQM.Measurement.bornProb_nonneg`, `…sum_bornProb_eq_one`) are still unproved frozen
candidates (`QITFoundation/Frozen/Statements.lean`, not imported by the library), so they are proved
here under helper names that cannot collide with the drop-ins once those are proved.
-/

open scoped TensorProduct

namespace Wilde.Ch11

open AxQM

universe u

namespace R50Aux

variable {ι : Type*} [Fintype ι] {S : QSystem}

/-- Born probabilities are nonnegative: `Tr{M† M ρ} = Tr{M ρ M†}` and `M ρ M†` is positive
(Nielsen & Chuang §2.2.3, §2.4.1; Wilde eq. (4.93)). -/
theorem bornProb_nonneg (m : Measurement ι S) (ρ : State S) (i : ι) : 0 ≤ m.bornProb ρ i :=
  Measurement.bornProb_nonneg m ρ i

/-- Born probabilities sum to one: by linearity of the trace and completeness
`∑ᵢ Mᵢ† Mᵢ = I`, `∑ᵢ Tr{Mᵢ† Mᵢ ρ} = Tr ρ = 1` (Nielsen & Chuang §2.2.3, Postulate 3). -/
theorem sum_bornProb_eq_one (m : Measurement ι S) (ρ : State S) : ∑ i, m.bornProb ρ i = 1 :=
  Measurement.sum_bornProb_eq_one m ρ

end R50Aux

variable {A B : QSystem} {r : ℕ}

/-- Wilde's post-measurement classical–quantum state `σ_XB = ∑ₓ |x⟩⟨x|_X ⊗ Tr_A[(Λ^x_A ⊗ I_B) ρ_AB]`
for the measurement `m` on `A` (with `Λ^x = M_x† M_x`), as a `State (qudit r ⊗ B)`: the Born mixture
of register kets tensored with the normalised post-measurement `B`-marginals (outcomes of probability
zero contribute nothing). -/
noncomputable def measuredCQ (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    State (qudit r ⊗ B) :=
  State.mix (fun x => (m.onLeft B).bornProb ρ x) (fun x => R50Aux.bornProb_nonneg _ _ x)
    (R50Aux.sum_bornProb_eq_one _ _)
    (fun x => (quditBasis x).toState.tmul
      (if h : (m.onLeft B).bornProb ρ x ≠ 0 then ((m.onLeft B).postMeasurement ρ x h).reducedRight
       else ρ.reducedRight))

/-- Wilde's incompatibility `c ≡ max_{x,z} ‖√Λ^x √Γ^z‖²_∞`, for the square-root measurements of two
POVMs on `A` (`Measurement.ofPOVM` has `op x = √Λ^x`). -/
noncomputable def incompat (mΛ mΓ : Measurement (Fin r) A) : ℝ :=
  ⨆ x : Fin r, ⨆ z : Fin r, ‖(mΛ.op x).comp (mΓ.op z)‖ ^ 2

/-- **The statement of Wilde Theorem 11.9.5** (Uncertainty Principle with Quantum Memory), as a
proposition about the system `A` and the outcome count `r`: for every memory `B`, state `ρ_AB` and
POVMs `{Λ^x}`, `{Γ^z}` on `A` with `{Γ^z}` rank one,
`H(X|B)_σ + H(Z|B)_τ ≥ log(1/c) + H(A|B)_ρ` (nats). -/
def UncertaintyWithMemory (A : QSystem.{u}) (r : ℕ) : Prop :=
  ∀ (B : QSystem.{u}) (ρ : State (A ⊗ B)) (Λ Γ : POVM (Fin r) ℂ A.space),
    (∀ z, ∃ v : A.space, Γ.elements z = InnerProductSpace.rankOne ℂ v v) →
    Real.log (1 / incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ)) + ρ.condVonNeumannEntropy
      ≤ (measuredCQ (Measurement.ofPOVM Λ) ρ).condVonNeumannEntropy
        + (measuredCQ (Measurement.ofPOVM Γ) ρ).condVonNeumannEntropy

end Wilde.Ch11
