import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.DilationSuper
import QITFoundation.R50.Wilde.Core.IsometricExtension
import QITFoundation.R50.Wilde.Core.MutualInfoRelEntropy
import QITFoundation.R50.Wilde.Core.RelativeEntropyChannelBetween
import QITFoundation.R50.Wilde.Core.SupportProductMarginals
import QITFoundation.R50.Wilde.Core.TensorChannelDilation
import QITFoundation.R50.Wilde.Core.TensorChannelExt
import QITFoundation.R50.Wilde.Core.TensorChannelOf

/-!
# The marginals of a tensor-product channel between systems

Ported from the Apache-2.0 formalization of Wilde's text by the same author.

`Tr_D ((f ⊗ g) χ) = f (Tr_B χ)` and its mirror: each factor of a product channel sees its own
factor's marginal only, on every state and at unequal dimensions (N&C §8.2).

Both sides are linear maps on operators — the left through the superoperator `IsChannelTo` carries
for `tensorChannelOf`, the right through the one it carries for `f` — so they agree once they agree
on product states (`superoperator_ext_of_forall_tmul'`, whose codomain is an arbitrary `ℂ`-module).
The same extension identifies any channel pinned on product states with `tensorChannelOf`, and
gives data processing of mutual information under a product of channels (Wilde §11.9).
-/

namespace Wilde.Core

open AxQM
open scoped TensorProduct

variable {A B C D : QSystem}

/-- **The left marginal as a linear map on operators**: `(Tr_B ρ).op = traceOutHom A B ρ.op`. -/
theorem op_reducedLeft (ρ : State (A ⊗ B)) : ρ.reducedLeft.op = traceOutHom A B ρ.op := by
  rw [State.reducedLeft_op]
  rfl

/-- **The right marginal as a linear map on operators**: `(Tr_A ρ).op = traceOutLeftHom A B ρ.op`. -/
theorem op_reducedRight (ρ : State (A ⊗ B)) : ρ.reducedRight.op = traceOutLeftHom A B ρ.op := by
  rw [State.reducedRight_op]
  rfl

/-- **The first factor sees its own input only**: `Tr_D ((f ⊗ g) χ) = f (Tr_B χ)`. -/
theorem tensorChannelOf_reducedLeft (f : State A → State C) (hf : IsChannelTo f)
    (g : State B → State D) (hg : IsChannelTo g) (χ : State (A ⊗ B)) :
    (tensorChannelOf f hf g hg χ).reducedLeft = f χ.reducedLeft := by
  obtain ⟨Φ, -, -, hΦ⟩ := isChannelTo_tensorChannelOf f hf g hg
  -- `id hf`, not `hf`: destructuring `hf` itself would clear it, and `hΦ` depends on it.
  obtain ⟨Φf, -, -, hΦf⟩ := id hf
  have hEq : (traceOutHom C D) ∘ₗ Φ = Φf ∘ₗ (traceOutHom A B) := by
    refine superoperator_ext_of_forall_tmul' (fun ρ σ => ?_)
    have hl : (traceOutHom C D) (Φ (TensorProduct.mapL ρ.op σ.op)) = (f ρ).op := by
      rw [← State.tmul_op, ← hΦ, tensorChannelOf_tmul, ← op_reducedLeft, State.reducedLeft_tmul]
    have hr : Φf ((traceOutHom A B) (TensorProduct.mapL ρ.op σ.op)) = (f ρ).op := by
      rw [← State.tmul_op, ← op_reducedLeft, State.reducedLeft_tmul, hΦf]
    exact hl.trans hr.symm
  apply State.ext
  rw [op_reducedLeft, hΦ, hΦf, op_reducedLeft χ]
  simpa using LinearMap.congr_fun hEq χ.op

/-- **The second factor sees its own input only**: `Tr_C ((f ⊗ g) χ) = g (Tr_A χ)`. -/
theorem tensorChannelOf_reducedRight (f : State A → State C) (hf : IsChannelTo f)
    (g : State B → State D) (hg : IsChannelTo g) (χ : State (A ⊗ B)) :
    (tensorChannelOf f hf g hg χ).reducedRight = g χ.reducedRight := by
  obtain ⟨Φ, -, -, hΦ⟩ := isChannelTo_tensorChannelOf f hf g hg
  obtain ⟨Φg, -, -, hΦg⟩ := id hg
  have hEq : (traceOutLeftHom C D) ∘ₗ Φ = Φg ∘ₗ (traceOutLeftHom A B) := by
    refine superoperator_ext_of_forall_tmul' (fun ρ σ => ?_)
    have hl : (traceOutLeftHom C D) (Φ (TensorProduct.mapL ρ.op σ.op)) = (g σ).op := by
      rw [← State.tmul_op, ← hΦ, tensorChannelOf_tmul, ← op_reducedRight, State.reducedRight_tmul]
    have hr : Φg ((traceOutLeftHom A B) (TensorProduct.mapL ρ.op σ.op)) = (g σ).op := by
      rw [← State.tmul_op, ← op_reducedRight, State.reducedRight_tmul, hΦg]
    exact hl.trans hr.symm
  apply State.ext
  rw [op_reducedRight, hΦ, hΦg, op_reducedRight χ]
  simpa using LinearMap.congr_fun hEq χ.op

/-- **A channel pinned on product states is `tensorChannelOf`.** A channel `h` between systems
with `h (ρ ⊗ σ) = f ρ ⊗ g σ` agrees with `tensorChannelOf f hf g hg` on every state, entangled
inputs included: both are linear on operators and product operators span. -/
theorem eq_tensorChannelOf_of_forall_tmul {f : State A → State C} (hf : IsChannelTo f)
    {g : State B → State D} (hg : IsChannelTo g)
    {h : State (A ⊗ B) → State (C ⊗ D)} (hh : IsChannelTo h)
    (hprod : ∀ (ρ : State A) (σ : State B), h (ρ.tmul σ) = (f ρ).tmul (g σ))
    (χ : State (A ⊗ B)) : h χ = tensorChannelOf f hf g hg χ := by
  obtain ⟨Φ, -, -, hΦ⟩ := hh
  obtain ⟨Ψ, -, -, hΨ⟩ := isChannelTo_tensorChannelOf f hf g hg
  have hEq : Φ = Ψ := by
    refine superoperator_ext_of_forall_tmul' (fun ρ σ => ?_)
    have hl : Φ (TensorProduct.mapL ρ.op σ.op) = (h (ρ.tmul σ)).op := by
      rw [← State.tmul_op, hΦ]
    have hr : Ψ (TensorProduct.mapL ρ.op σ.op)
        = (tensorChannelOf f hf g hg (ρ.tmul σ)).op := by
      rw [← State.tmul_op, hΨ]
    rw [hl, hr, hprod, tensorChannelOf_tmul]
  apply State.ext
  rw [hΦ, hEq, hΨ]

/-- **`I(f(A); g(B)) ≤ I(A;B)`**: mutual information never increases under a product of two
channels between systems, at unequal input and output dimensions (Wilde §11.9).

`I = D(ρ ‖ ρ_A ⊗ ρ_B)` at both ends (`quantumRelativeEntropy_tmul_reduced`); the product channel
takes `ρ_A ⊗ ρ_B` to `f(ρ_A) ⊗ g(ρ_B)`, which are exactly the output's marginals; and relative
entropy decreases under the channel (`quantumRelativeEntropy_le_of_isChannelBetween`), whose
support hypothesis is `hasSupportLE_op_tmul_reduced`. The instance binder is the standing
hypothesis of that monotonicity theorem, carried rather than discharged. -/
theorem vonNeumannMutualInfo_tensorChannelOf_le
    [Nonempty (Wilde.Core.Coding.krausIdxBetween (A ⊗ B) (C ⊗ D))]
    (f : State A → State C) (hf : IsChannelTo f)
    (g : State B → State D) (hg : IsChannelTo g) (χ : State (A ⊗ B)) :
    (tensorChannelOf f hf g hg χ).vonNeumannMutualInfo ≤ χ.vonNeumannMutualInfo := by
  obtain ⟨Φ, hcp, htp, hΦ⟩ := isChannelTo_tensorChannelOf f hf g hg
  have hmono := quantumRelativeEntropy_le_of_isChannelBetween (N := Φ) ⟨hcp, htp⟩
    χ.isPositive_op (χ.reducedLeft.tmul χ.reducedRight).isPositive_op
    (hasSupportLE_op_tmul_reduced χ)
  have hL : (tensorChannelOf f hf g hg χ).vonNeumannMutualInfo
      = (Φ χ.op).quantumRelativeEntropy (Φ (χ.reducedLeft.tmul χ.reducedRight).op) := by
    rw [← quantumRelativeEntropy_tmul_reduced, State.quantumRelativeEntropy_def, hΦ,
      tensorChannelOf_reducedLeft, tensorChannelOf_reducedRight, ← tensorChannelOf_tmul f hf g hg,
      hΦ]
  have hR : χ.vonNeumannMutualInfo
      = χ.op.quantumRelativeEntropy (χ.reducedLeft.tmul χ.reducedRight).op := by
    rw [← quantumRelativeEntropy_tmul_reduced, State.quantumRelativeEntropy_def]
  rw [hL, hR]
  exact hmono

end Wilde.Core
