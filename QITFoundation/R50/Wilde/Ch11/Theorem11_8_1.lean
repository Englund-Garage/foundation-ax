/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.CFC
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.Trace
import QITFoundation.Mathlib.QuantumRelativeEntropy
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyMonotone
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Wilde.Core.StinespringDilation

/-!
# Wilde Theorem 11.8.1 — monotonicity of the quantum relative entropy under a channel

Ported from upstream-Wilde (Apache-2.0) for the R50 rebuild of ax-foundations.

**Source passage.** `wilde-ch11-quantum-information-and-entropy.tex:1532–1546 (label)`, the theorem
`thm-qie:mono-rel-ent`:

> Let `ρ ∈ 𝒟(ℋ)`, `σ ∈ ℒ(ℋ)` be positive semi-definite, and `𝒩 : ℒ(ℋ) → ℒ(ℋ′)` be a quantum
> channel. The quantum relative entropy can only decrease or stay the same if we apply the same
> quantum channel `𝒩` to `ρ` and `σ`: `D(ρ‖σ) ≥ D(𝒩(ρ)‖𝒩(σ))`.

**The book states this theorem without proof.** The theorem block ends and the next theorem
(`thm-qie:non-neg-rel-ent`, non-negativity) immediately *uses* it, taking the channel to be the
trace-out map. The route below is the one advertised by the docstring of
`quantumRelativeEntropy_conj_isometry`, "the dilation half of the Stinespring channel-DPI: with the
partial-trace DPI it yields `D(Φρ ‖ Φσ) ≤ D(ρ ‖ σ)`".

## The route

With `V` the Stinespring dilation of the Kraus family (`Wilde.Core.dilationOf`, `x ↦ ∑ₖ Eₖx ⊗ bₖ`):

```
D(∑ EρE† ‖ ∑ EσE†) = D(Tr_F VρV† ‖ Tr_F VσV†)   -- `partialTraceRight_conj_dilationOf`
                   ≤ D(VρV† ‖ VσV†)             -- `..._partialTraceRight_le_of_hasSupportLE`
                   = D(ρ ‖ σ)                    -- `..._conj_isometry`, from `V†V = 1`
```

`V` is an isometry exactly because the family is complete: `adjoint_dilationOf_comp_self` turns
`V†V` into `∑ₖ Eₖ†Eₖ`, which the hypothesis `hE` says is `1`.

## The support hypothesis is Wilde's own, not a strengthening

Wilde's Definition `def-qie:q-rel-ent` defines `D(ρ‖σ) ≡ Tr{ρ[log ρ − log σ]}` **if**
`supp(ρ) ⊆ supp(σ)`, and `+∞` otherwise, with `supp(A) ≡ ker(A)^⊥`. So `supp(ρ) ⊆ supp(σ)` is
`ker σ ⊆ ker ρ`, which is `HasSupportLE ρ σ` **definitionally**. This is exactly the condition under
which Wilde's `D` is finite and equal to the formula this development computes; off it his
`D(ρ‖σ)` is `+∞` and his inequality holds trivially.

`ρ` is only required to be positive here, where Wilde has `ρ ∈ 𝒟(ℋ)` (trace one), so on that axis
this is *more* general than the book.

## Named gaps — why the row is `partial`

1. **The channel is presented by a complete Kraus family** (`∑ᵢ Eᵢ† Eᵢ = 1`) rather than quantified
   over abstract quantum channels as Wilde does. Every channel admits such a family (the
   operator-sum theorem), but that bridge is not threaded here.
2. **`quantumRelativeEntropy` is real-valued in this development**, so Wilde's `+∞` branch — where
   the support condition fails and his inequality holds vacuously — is outside the statement rather
   than proved.

## Standing hypotheses

* `E : ι → H →L[ℂ] K` with `∑ i, adjoint (E i) ∘L E i = 1` — completeness.
* `hρ hσ : IsPositive`, `hsupp : HasSupportLE ρ σ` — as above.
* `[Nonempty ι]` — needed by the partial-trace monotonicity (`dim F > 0`). A Kraus family is
  nonempty, so this is not a restriction on the mathematics, but it is stated.
* `[IsScalarTower ℝ ℂ (H →L[ℂ] H)]` and the same on `K ⊗[ℂ] EuclideanSpace ℂ ι` — carried as
  variables, following `quantumRelativeEntropy_conj_isometry`.
-/

open ContinuousLinearMap LinearMap TensorProduct
open scoped TensorProduct

noncomputable section

namespace Wilde.Ch11

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [IsScalarTower ℝ ℂ (H →L[ℂ] H)]
  [IsScalarTower ℝ ℂ (K ⊗[ℂ] EuclideanSpace ℂ ι →L[ℂ] K ⊗[ℂ] EuclideanSpace ℂ ι)]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [IsScalarTower ℝ ℂ (H →L[ℂ] H)] in
/-- An isometry is injective: `V†V = 1` sends `V x = V y` back to `x = y`. -/
theorem injective_of_adjoint_comp_self {V : H →L[ℂ] K} (hV : adjoint V ∘L V = 1) :
    Function.Injective V := by
  intro x y hxy
  have h : (adjoint V ∘L V) x = (adjoint V ∘L V) y := by
    simp only [ContinuousLinearMap.comp_apply, hxy]
  rwa [hV, one_apply_eq_self, one_apply_eq_self] at h

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [IsScalarTower ℝ ℂ (H →L[ℂ] H)] in
/-- **Support containment survives isometric conjugation.** If `supp ρ ⊆ supp σ` then
`supp (VρV†) ⊆ supp (VσV†)`, so the conjugated pair still satisfies Wilde's support condition. -/
theorem hasSupportLE_conj_isometry {V : H →L[ℂ] K} (hV : adjoint V ∘L V = 1)
    {ρ σ : H →L[ℂ] H} (h : HasSupportLE ρ σ) :
    HasSupportLE (V ∘L ρ ∘L adjoint V) (V ∘L σ ∘L adjoint V) := by
  intro x hx
  have hinj := injective_of_adjoint_comp_self hV
  have hσ : σ (adjoint V x) = 0 := by
    apply hinj
    simpa using hx
  have hρ : ρ (adjoint V x) = 0 := h hσ
  simp [hρ]

/-- **Wilde Theorem 11.8.1** (`thm-qie:mono-rel-ent`), for a channel presented by a complete Kraus
family and on Wilde's own support condition. `D(𝒩(ρ) ‖ 𝒩(σ)) ≤ D(ρ ‖ σ)`, by Stinespring: dilate the
family to an isometry `V`, conjugate (which the relative entropy does not see), and discard the
environment (which can only decrease it). See the module docstring for the two named gaps. -/
theorem quantumRelativeEntropy_krausSum_le (E : ι → H →L[ℂ] K)
    (hE : (∑ i, adjoint (E i) ∘L E i) = 1)
    {ρ σ : H →L[ℂ] H} (hρ : ρ.IsPositive) (hσ : σ.IsPositive)
    (hsupp : HasSupportLE ρ σ) :
    (krausSumₗ E ρ).quantumRelativeEntropy (krausSumₗ E σ)
      ≤ ρ.quantumRelativeEntropy σ := by
  classical
  set b := EuclideanSpace.basisFun ι ℂ with hb
  set V : H →ₗ[ℂ] K ⊗[ℂ] EuclideanSpace ℂ ι :=
    Wilde.Core.dilationOf b (fun i => (E i : H →ₗ[ℂ] K)) with hV
  set Vc : H →L[ℂ] K ⊗[ℂ] EuclideanSpace ℂ ι := LinearMap.toContinuousLinearMap V with hVc
  -- completeness of the family is exactly `V† V = 1`
  have hViso : adjoint Vc ∘L Vc = 1 := by
    apply ContinuousLinearMap.coe_injective
    rw [ContinuousLinearMap.toLinearMap_comp, hVc, ← LinearMap.adjoint_toContinuousLinearMap,
      LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap, hV,
      Wilde.Core.adjoint_dilationOf_comp_self, ← hE, ContinuousLinearMap.toLinearMap_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    rfl
  -- discarding the environment from the conjugation returns the Kraus sum
  have hbridge : ∀ X : H →L[ℂ] H,
      LinearMap.toContinuousLinearMap
          (LinearMap.partialTraceRight b
            ((Vc ∘L X ∘L adjoint Vc : (K ⊗[ℂ] EuclideanSpace ℂ ι) →L[ℂ] _) :
              (K ⊗[ℂ] EuclideanSpace ℂ ι) →ₗ[ℂ] _))
        = krausSumₗ E X := by
    intro X
    have hco : ((Vc ∘L X ∘L adjoint Vc : (K ⊗[ℂ] EuclideanSpace ℂ ι) →L[ℂ] _) :
        (K ⊗[ℂ] EuclideanSpace ℂ ι) →ₗ[ℂ] _)
        = V ∘ₗ (X : H →ₗ[ℂ] H) ∘ₗ LinearMap.adjoint V := by
      rw [hVc, ← LinearMap.adjoint_toContinuousLinearMap]
      rfl
    rw [hco, hV, Wilde.Core.partialTraceRight_conj_dilationOf]
    apply ContinuousLinearMap.coe_injective
    rw [LinearMap.coe_toContinuousLinearMap, krausSumₗ_apply, ContinuousLinearMap.toLinearMap_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_toLinearMap]
    rfl
  have hP : (Vc ∘L ρ ∘L adjoint Vc).IsPositive := hρ.conj_adjoint Vc
  have hQ : (Vc ∘L σ ∘L adjoint Vc).IsPositive := hσ.conj_adjoint Vc
  have hPQ : HasSupportLE (Vc ∘L ρ ∘L adjoint Vc) (Vc ∘L σ ∘L adjoint Vc) :=
    hasSupportLE_conj_isometry hViso hsupp
  calc (krausSumₗ E ρ).quantumRelativeEntropy (krausSumₗ E σ)
      = (LinearMap.toContinuousLinearMap (LinearMap.partialTraceRight b
            ((Vc ∘L ρ ∘L adjoint Vc : (K ⊗[ℂ] EuclideanSpace ℂ ι) →L[ℂ] _) :
              (K ⊗[ℂ] EuclideanSpace ℂ ι) →ₗ[ℂ] _))).quantumRelativeEntropy
          (LinearMap.toContinuousLinearMap (LinearMap.partialTraceRight b
            ((Vc ∘L σ ∘L adjoint Vc : (K ⊗[ℂ] EuclideanSpace ℂ ι) →L[ℂ] _) :
              (K ⊗[ℂ] EuclideanSpace ℂ ι) →ₗ[ℂ] _))) := by
        rw [hbridge ρ, hbridge σ]
    _ ≤ (Vc ∘L ρ ∘L adjoint Vc).quantumRelativeEntropy (Vc ∘L σ ∘L adjoint Vc) :=
        quantumRelativeEntropy_partialTraceRight_le_of_hasSupportLE b hP hQ hPQ
    _ = ρ.quantumRelativeEntropy σ :=
        quantumRelativeEntropy_conj_isometry hViso hρ.isSelfAdjoint hσ.isSelfAdjoint

end Wilde.Ch11
