/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.CFC
import QITFoundation.Mathlib.CFCSpectral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ToMathlib.Analysis.InnerProductSpace.CFCTensor
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.Mathlib.DensityOperatorOps
import ToMathlib.Analysis.InnerProductSpace.Positive
import QITFoundation.Mathlib.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.PseudoInverse
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.InnerProductSpace.Spectrum
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Core.SupportProductMarginals
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Support-restricted log additivity on a tensor product

Port of the the Wilde formalization shared-tier module `Wilde/Core/SupportLogAdditivity.lean` (Apache-2.0)
onto ax-foundations and upstream Mathlib.

## What is here

`cfc_log_tmul_reduced_comp_op` : for EVERY bipartite state `ρ`, with no faithfulness anywhere,

  `log (ρ_A ⊗ ρ_B) ∘ ρ = (log ρ_A ⊗ 1 + 1 ⊗ log ρ_B) ∘ ρ`.

It is the State-tier corollary of an operator-tier theorem `cfc_log_mapL_comp_of_hasSupportLE`,
which takes the two eigen-decompositions and the support condition, and which rests on the
one-vector statement `cfc_log_mapL_apply_tmul_of_ne_zero`.

## This is a restriction, not a weakening

The unrestricted identity `log (A ⊗ B) = log A ⊗ 1 + 1 ⊗ log B` is false off the joint support
under the convention `Real.log 0 = 0`: at an index with `λᵢ = 0` and `μⱼ > 0` the left side is
`log (0 · μⱼ) = 0` while the right side is `log μⱼ`. Smallest counterexample, two qubits:
`A = diag(1,0)`, `B = 2·I`, `ρ = |e₂⊗f₁⟩⟨e₂⊗f₁|`; the traces are `0` and `log 2`. The support
condition fails there exactly as it must (`e₂⊗f₁ ∈ ker (A ⊗ B)` while `ρ (e₂⊗f₁) ≠ 0`). The
discrepancy `log μⱼ` vanishes at `μⱼ = 1`, so a falsifier must take `μⱼ > 0` and `μⱼ ≠ 1`.

## Proof route

Pointwise on the joint eigenbasis `bE ⊗ bF` (Nielsen & Chuang §2.1.7–2.1.8; Wilde §3.3, the
spectral calculus of a tensor product). The only genuine use of the eigenvalues is
`Real.log_mul`, which needs `≠ 0`, not `> 0`. Continuity of `log` on the finite real spectrum
is supplied by `IsSelfAdjoint.continuousOn_log_spectrum`, which carries no positivity, so no
positivity of `A`, `B` or `ρ` is needed: self-adjointness plus the support condition suffice.

## `IsSelfAdjoint ρ` is load-bearing

`HasSupportLE ρ W` is `ker W ≤ ker ρ`; the proof needs `range ρ ⊆ range W`, and the two are
equivalent only through `range = (ker)ᗮ`, i.e. through self-adjointness. Without it the
operator-tier theorem is false: with `A = diag(1,0)`, `B = 2·I` and the non-self-adjoint
`ρ = |e₂⊗f₁⟩⟨e₁⊗f₁|`, the support hypothesis holds yet at `v = e₁⊗f₁` the two sides differ by
`−log 2 · (e₂⊗f₁)`.
-/

open scoped InnerProductSpace TensorProduct
open ContinuousLinearMap

namespace Wilde.Core

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]

/-- **Tensor log splits on a joint eigenvector with both eigenvalues nonzero.** No positivity of
`A` or `B` is assumed — only self-adjointness, and `a ≠ 0`, `b ≠ 0` at this one vector. The
single genuine use of the eigenvalues is `Real.log_mul`, which needs `≠ 0`.

`ha`/`hb` are not the weakest hypothesis: under `log 0 = 0` the conclusion also holds at
`a = b = 0`, where both sides are `0`. -/
theorem cfc_log_mapL_apply_tmul_of_ne_zero
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {x : E} {y : F} {a b : ℝ} (hx : A x = (a : ℂ) • x) (hy : B y = (b : ℂ) • y)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    cfc Real.log (TensorProduct.mapL A B) (x ⊗ₜ[ℂ] y)
      = (TensorProduct.mapL (cfc Real.log A) (1 : F →L[ℂ] F)
          + TensorProduct.mapL (1 : E →L[ℂ] E) (cfc Real.log B)) (x ⊗ₜ[ℂ] y) := by
  have hAB : IsSelfAdjoint (TensorProduct.mapL A B) := hA.tensorMapL hB
  have hxy : (TensorProduct.mapL A B) (x ⊗ₜ[ℂ] y) = ((a * b : ℝ) : ℂ) • (x ⊗ₜ[ℂ] y) := by
    rw [TensorProduct.mapL_tmul, hx, hy]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1
    push_cast
    ring_nf
  rw [hAB.cfc_apply_smul_of_apply_eq_smul (n := Module.finrank ℂ (E ⊗[ℂ] F)) rfl
      hAB.continuousOn_log_spectrum hxy,
    add_apply, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
    one_apply_eq_self, one_apply_eq_self,
    hA.cfc_apply_smul_of_apply_eq_smul (n := Module.finrank ℂ E) rfl
      hA.continuousOn_log_spectrum hx,
    hB.cfc_apply_smul_of_apply_eq_smul (n := Module.finrank ℂ F) rfl
      hB.continuousOn_log_spectrum hy,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
  congr 1
  exact_mod_cast Real.log_mul ha hb

/-- **Support-restricted log additivity, operator tier.** Composition on the right by `ρ` puts
the argument where the identity lives: `(X ∘L ρ) v = X (ρ v)` lands in `range ρ`, which the
support condition and `IsSelfAdjoint ρ` place inside `supp (A ⊗ B)`.

`hA` and `hB` are convenience: an orthonormal eigenbasis with real eigenvalues already forces
self-adjointness. -/
theorem cfc_log_mapL_comp_of_hasSupportLE
    {ιE ιF : Type*} [Fintype ιE] [Fintype ιF]
    (bE : OrthonormalBasis ιE ℂ E) (bF : OrthonormalBasis ιF ℂ F)
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} {ρ : (E ⊗[ℂ] F) →L[ℂ] (E ⊗[ℂ] F)}
    {lam : ιE → ℝ} {mu : ιF → ℝ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hρ : IsSelfAdjoint ρ)
    (hE : ∀ i, A (bE i) = (lam i : ℂ) • bE i)
    (hF : ∀ j, B (bF j) = (mu j : ℂ) • bF j)
    (hsupp : ρ.HasSupportLE (TensorProduct.mapL A B)) :
    (cfc Real.log (TensorProduct.mapL A B)) ∘L ρ
      = (TensorProduct.mapL (cfc Real.log A) (1 : F →L[ℂ] F)
          + TensorProduct.mapL (1 : E →L[ℂ] E) (cfc Real.log B)) ∘L ρ := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply]
  set b := bE.tensorProduct bF with hb
  set x := ρ v with hxdef
  -- a joint eigenvector at a zero product eigenvalue lies in `ker (A ⊗ B) ≤ ker ρ`
  have hker : ∀ p : ιE × ιF, lam p.1 * mu p.2 = 0 → ρ (b p) = 0 := by
    intro p hp
    refine hsupp.apply_eq_zero (σ := TensorProduct.mapL A B) ?_
    rw [hb, OrthonormalBasis.tensorProduct_apply', TensorProduct.mapL_tmul, hE, hF]
    rcases mul_eq_zero.mp hp with h0 | h0 <;> simp [h0]
  -- hence `x = ρ v` has no component there: this is where `IsSelfAdjoint ρ` is used
  have hcoef : ∀ p : ιE × ιF, lam p.1 * mu p.2 = 0 → ⟪b p, x⟫_ℂ = 0 := by
    intro p hp
    have hadj : ⟪b p, ρ v⟫_ℂ = ⟪ρ (b p), v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hρ.adjoint_eq]
    rw [hxdef, hadj, hker p hp, inner_zero_left]
  have hxe : x = ∑ p, ⟪b p, x⟫_ℂ • b p := (b.sum_repr' x).symm
  rw [hxe, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_smul]
  rcases eq_or_ne (lam p.1 * mu p.2) 0 with h | h
  · rw [hcoef p h]
    simp
  · congr 1
    rw [hb, OrthonormalBasis.tensorProduct_apply']
    exact cfc_log_mapL_apply_tmul_of_ne_zero hA hB (hE p.1) (hF p.2)
      (fun h0 => h (by rw [h0, zero_mul])) (fun h0 => h (by rw [h0, mul_zero]))

open AxQM in
/-- **Support-restricted log additivity, State tier.** For every bipartite state, with no
faithfulness assumption, the log of the product of its own marginals splits additively against
the state. The support hypothesis is discharged by `Wilde.Core.hasSupportLE_op_tmul_reduced`. -/
theorem cfc_log_tmul_reduced_comp_op {A B : QSystem} (ρ : State (A ⊗ B)) :
    (cfc Real.log (ρ.reducedLeft ⊗ ρ.reducedRight).op) ∘L ρ.op
      = (TensorProduct.mapL (cfc Real.log ρ.reducedLeft.op) (1 : B.space →L[ℂ] B.space)
          + TensorProduct.mapL (1 : A.space →L[ℂ] A.space) (cfc Real.log ρ.reducedRight.op))
            ∘L ρ.op := by
  have hsupp := hasSupportLE_op_tmul_reduced ρ
  rw [State.tmul_op] at hsupp ⊢
  exact cfc_log_mapL_comp_of_hasSupportLE
    ρ.reducedLeft.eigenbasis ρ.reducedRight.eigenbasis
    ρ.reducedLeft.isPositive_op.isSelfAdjoint ρ.reducedRight.isPositive_op.isSelfAdjoint
    ρ.isPositive_op.isSelfAdjoint
    (fun i => ρ.reducedLeft.op_apply_eigenbasis i)
    (fun j => ρ.reducedRight.op_apply_eigenbasis j)
    hsupp

end Wilde.Core
