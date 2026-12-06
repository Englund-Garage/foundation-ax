/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.InnerProductSpace.PosNegPart
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.Positive
import QITFoundation.Mathlib.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.TraceNorm
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import QITFoundation.Mathlib.TraceNormTensor
import AxQM.NC.Ch11.Theorem11_10
import AxQM.Postulates.API.MaximallyMixed
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.QA.Postulates.Evolution
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
import QITFoundation.R50.Wilde.Ch11.Proposition11_8_2
import QITFoundation.R50.Wilde.Ch11.RelativeEntropyScaling
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import QITFoundation.R50.Wilde.Ch11.CitedProbe
import QITFoundation.R50.Wilde.Ch11.Exercise11_7_5
import QITFoundation.R50.Wilde.Ch11.Theorem11_5_1
import QITFoundation.R50.Wilde.Core.StateNormalise

/-!
# Wilde Theorem 11.10.3 — the AFW inequality (continuity of the conditional entropy)

`wilde-ch11-quantum-information-and-entropy.tex:2808–2837` — `thm-qie:AFW-cont-ent`:

> Let `ρ_AB, σ_AB ∈ D(H_A ⊗ H_B)` with `½‖ρ_AB − σ_AB‖₁ ≤ ε`, `ε ∈ [0, 1]`. Then
> `|H(A|B)_ρ − H(A|B)_σ| ≤ 2ε log dim(H_A) + g₂(ε)`, `g₂(ε) ≡ (ε + 1) log₂(ε + 1) − ε log₂ ε`.

Ported from the Wilde formalization `Wilde/Ch11/Theorem11_10_3.lean` (Apache-2.0). Only the general-state clause
is here; the source does not prove the classical–quantum clauses either.

## What is proved, and in which units

`theorem11_10_3_condEntropy` (Wilde's domain `ε ∈ [0, 1]`) and its `0 ≤ ε` form
`abs_condEntropy_sub_le_of_traceDistance_le`: the general-state clause, in nats,
`|H(A|B)_ρ − H(A|B)_σ| ≤ 2ε log dim(H_A) + g₂(ε)` with `g₂(ε) = (1 + ε) log(1 + ε) − ε log ε`
(`g2`, natural logarithm). The trace distance is `State.traceDistance`, `½‖ρ − σ‖₁`.

## The proof (Wilde's, tex:2838–2924)

With `T = ½‖ρ − σ‖₁ ≤ ε` and `ρ − σ = P − Q` the Jordan split (`Tr P = Tr Q = T`,
`trace_posPart_sub_op`), set `Δ = (P + (ε − T)σ)/ε` and `Δ' = ((ε − T)σ + Q)/ε`, both density operators
(`Wilde.Core.State.ofPositive`), so that `ω = σ/(1+ε) + εΔ/(1+ε) = ρ/(1+ε) + εΔ'/(1+ε)`. Then the
mixing bound `condEntropy_mix_le` bounds `H(A|B)_ω` above, concavity (Exercise 11.7.5) bounds it below,
`(1+ε) h₂(ε/(1+ε)) = g₂(ε)` (`entropy_afwWeights`) and `|H(A|B)| ≤ log dim H_A` (Theorem 11.5.1) close
the one-sided bound; the other side swaps `ρ, σ`, and `ε = 0` forces `ρ = σ`.

## Port notes (R50)

* `instCompleteSpaceSpace_wilde`: the source declared an anonymous `instance (S : QSystem) :
  CompleteSpace S.space`. ax-foundations already registers `AxQM.QSystem.instCompleteSpaceSpace`,
  so the name is kept as a plain (non-instance) theorem; no duplicate instance is added.
* The source's witness section (`afw_witness*` and a `Nontrivial` instance) is not among the packet's
  declarations and is not ported.
-/

namespace Wilde.Ch11

open AxQM ContinuousLinearMap
open scoped TensorProduct

variable {A B : QSystem}

/-- `g₂(ε) = (1 + ε) log(1 + ε) − ε log ε` (nats). -/
noncomputable def g2 (ε : ℝ) : ℝ := (1 + ε) * Real.log (1 + ε) - ε * Real.log ε

/-- The two weights `(1/(1+ε), ε/(1+ε))`. -/
noncomputable def afwWeights (ε : ℝ) : Fin 2 → ℝ := ![1 / (1 + ε), ε / (1 + ε)]

theorem afwWeights_nonneg {ε : ℝ} (hε : 0 ≤ ε) : ∀ i, 0 ≤ afwWeights ε i := by
  intro i; fin_cases i <;> simp [afwWeights] <;> positivity

theorem afwWeights_sum {ε : ℝ} (hε : 0 ≤ ε) : ∑ i, afwWeights ε i = 1 := by
  have h1 : (1 + ε) ≠ 0 := by positivity
  simp [afwWeights, Fin.sum_univ_two]
  field_simp

theorem entropy_afwWeights {ε : ℝ} (hε : 0 < ε) :
    (1 + ε) * Real.entropy (afwWeights ε) = g2 ε := by
  have h1 : (1 + ε) ≠ 0 := by positivity
  simp only [Real.entropy, Fin.sum_univ_two, afwWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.negMulLog, g2]
  rw [Real.log_div (by norm_num) h1, Real.log_div hε.ne' h1, Real.log_one]
  field_simp
  ring

/-- **Upper bound on the conditional entropy of a mixture**: `H(A|B)_ω ≤ ∑ pᵢ H(A|B)_{ρᵢ} + H(p)`
(the mixing bound on `H(AB)` and concavity of `H(B)`). -/
theorem condEntropy_mix_le {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (ρ : ι → State (A ⊗ B)) :
    (State.mix p hp hsum ρ).condVonNeumannEntropy
      ≤ ∑ i, p i * (ρ i).condVonNeumannEntropy + Real.entropy p := by
  have h1 := State.vonNeumannEntropy_mix_le' p hp hsum ρ
  have h2 := Wilde.Ch11.Cited.entropy_concave p hp hsum (fun i => (ρ i).reducedRight)
  rw [← State.reducedRight_mix] at h2
  simp only [State.condVonNeumannEntropy, mul_sub, Finset.sum_sub_distrib]
  linarith

section Parts

variable {S : QSystem}

/-- Compatibility name for the source's anonymous `CompleteSpace S.space` instance. Not an instance:
`AxQM.QSystem.instCompleteSpaceSpace` already provides it. -/
theorem instCompleteSpaceSpace_wilde (S : QSystem) : CompleteSpace S.space := inferInstance

set_option synthInstance.maxHeartbeats 50000 in
/-- For states `ρ, σ`, with `D = ρ.op − σ.op`: `Tr D⁺ = Tr D⁻ = T(ρ, σ)` (as complex numbers), the Jordan
split of the trace norm together with `Tr D = 0`. -/
theorem trace_posPart_sub_op (ρ σ : State S) :
    LinearMap.trace ℂ S.space (((ρ.op - σ.op)⁺ : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)
      = (ρ.traceDistance σ : ℂ)
    ∧ LinearMap.trace ℂ S.space (((ρ.op - σ.op)⁻ : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)
      = (ρ.traceDistance σ : ℂ) := by
  have hD : IsSelfAdjoint (ρ.op - σ.op) :=
    ρ.isDensity.isPositive.isSelfAdjoint.sub σ.isDensity.isPositive.isSelfAdjoint
  have hPQ : ρ.op - σ.op = (ρ.op - σ.op)⁺ - (ρ.op - σ.op)⁻ := (CFC.posPart_sub_negPart _ hD).symm
  have hP : ((ρ.op - σ.op)⁺).IsPositive := isPositive_posPart _
  have htrD : LinearMap.trace ℂ S.space
      ((ρ.op - σ.op : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) = 0 := by
    rw [ContinuousLinearMap.toLinearMap_sub, map_sub, ρ.isDensity.trace_eq_one, σ.isDensity.trace_eq_one,
      sub_self]
  have htrPQ : LinearMap.trace ℂ S.space
        (((ρ.op - σ.op)⁺ : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)
      = LinearMap.trace ℂ S.space
        (((ρ.op - σ.op)⁻ : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) := by
    have h := htrD
    rw [hPQ, ContinuousLinearMap.toLinearMap_sub, map_sub, sub_eq_zero] at h
    exact h
  have hnorm := IsSelfAdjoint.traceNorm_eq_re_trace_posPart_add (ρ.op - σ.op) hD
  have hreP := Wilde.Core.trace_eq_ofReal_re_of_isPositive hP
  have hT : ρ.traceDistance σ
      = RCLike.re (LinearMap.trace ℂ S.space
          (((ρ.op - σ.op)⁺ : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)) := by
    rw [State.traceDistance, hnorm]
    have : RCLike.re (LinearMap.trace ℂ S.space
          (((ρ.op - σ.op)⁻ : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space))
        = RCLike.re (LinearMap.trace ℂ S.space
          (((ρ.op - σ.op)⁺ : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space)) := by
      rw [htrPQ]
    rw [this]; ring
  refine ⟨?_, ?_⟩
  · rw [hT]; exact hreP
  · rw [hT, ← htrPQ]; exact hreP

end Parts

/-- The one-sided AFW bound at `ε > 0`. -/
theorem condEntropy_sub_le_of_traceDistance_le (ρ σ : State (A ⊗ B)) {ε : ℝ} (hε : 0 < ε)
    (hT : ρ.traceDistance σ ≤ ε) :
    σ.condVonNeumannEntropy - ρ.condVonNeumannEntropy ≤ 2 * ε * Real.log A.dim + g2 ε := by
  obtain ⟨htrP, htrQ⟩ := trace_posPart_sub_op ρ σ
  have hD : IsSelfAdjoint (ρ.op - σ.op) :=
    ρ.isDensity.isPositive.isSelfAdjoint.sub σ.isDensity.isPositive.isSelfAdjoint
  have hPQ : ρ.op - σ.op = (ρ.op - σ.op)⁺ - (ρ.op - σ.op)⁻ := (CFC.posPart_sub_negPart _ hD).symm
  have hP : ((ρ.op - σ.op)⁺).IsPositive := isPositive_posPart _
  have hQ : ((ρ.op - σ.op)⁻).IsPositive := isPositive_negPart _
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ρ.traceDistance σ := ⟨_, rfl⟩
  rw [← hTdef] at htrP htrQ hT
  have hεT : 0 ≤ ε - T := by linarith
  -- the padded parts, with complex scalars throughout
  have hσpos : ((((ε - T : ℝ) : ℂ)) • σ.op).IsPositive := by
    rw [Complex.coe_smul]; exact σ.isDensity.isPositive.smul_real_of_nonneg hεT
  have htrσ : LinearMap.trace ℂ (A ⊗ B).space
      (((((ε - T : ℝ) : ℂ)) • σ.op : (A ⊗ B).space →L[ℂ] (A ⊗ B).space)
        : (A ⊗ B).space →ₗ[ℂ] (A ⊗ B).space) = ((ε - T : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, σ.isDensity.trace_eq_one, smul_eq_mul, mul_one]
  have hP'pos : ((ρ.op - σ.op)⁺ + (((ε - T : ℝ) : ℂ)) • σ.op).IsPositive := hP.add hσpos
  have hP'tr : LinearMap.trace ℂ (A ⊗ B).space
      (((ρ.op - σ.op)⁺ + (((ε - T : ℝ) : ℂ)) • σ.op : (A ⊗ B).space →L[ℂ] (A ⊗ B).space)
        : (A ⊗ B).space →ₗ[ℂ] (A ⊗ B).space) = (ε : ℂ) := by
    rw [ContinuousLinearMap.toLinearMap_add, map_add, htrP, htrσ]; push_cast; ring
  have hQ'pos : ((((ε - T : ℝ) : ℂ)) • σ.op + (ρ.op - σ.op)⁻).IsPositive := hσpos.add hQ
  have hQ'tr : LinearMap.trace ℂ (A ⊗ B).space
      (((((ε - T : ℝ) : ℂ)) • σ.op + (ρ.op - σ.op)⁻ : (A ⊗ B).space →L[ℂ] (A ⊗ B).space)
        : (A ⊗ B).space →ₗ[ℂ] (A ⊗ B).space) = (ε : ℂ) := by
    rw [ContinuousLinearMap.toLinearMap_add, map_add, htrQ, htrσ]; push_cast; ring
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : State (A ⊗ B),
      Δ.op = ((ε : ℂ))⁻¹ • ((ρ.op - σ.op)⁺ + (((ε - T : ℝ) : ℂ)) • σ.op) :=
    ⟨Wilde.Core.State.ofPositive _ hP'pos hε hP'tr,
      Wilde.Core.State.ofPositive_op_complex _ hP'pos hε hP'tr⟩
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ' : State (A ⊗ B),
      Δ'.op = ((ε : ℂ))⁻¹ • ((((ε - T : ℝ) : ℂ)) • σ.op + (ρ.op - σ.op)⁻) :=
    ⟨Wilde.Core.State.ofPositive _ hQ'pos hε hQ'tr,
      Wilde.Core.State.ofPositive_op_complex _ hQ'pos hε hQ'tr⟩
  have hp := afwWeights_nonneg hε.le
  have hsum := afwWeights_sum hε.le
  -- ω in its two presentations: σ + P = ρ + Q
  have hkey : σ.op + (ρ.op - σ.op)⁺ = ρ.op + (ρ.op - σ.op)⁻ := by
    have h := hPQ
    rw [sub_eq_sub_iff_add_eq_add] at h
    rw [add_comm σ.op, h, add_comm]
  have hc : ((ε / (1 + ε) : ℝ) : ℂ) * (ε : ℂ)⁻¹ = ((1 / (1 + ε) : ℝ) : ℂ) := by
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have h1c : (1 + (ε : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 1 + ε := by positivity
      exact_mod_cast this.ne'
    push_cast; field_simp
  have hω : State.mix (afwWeights ε) hp hsum ![σ, Δ] = State.mix (afwWeights ε) hp hsum ![ρ, Δ'] := by
    apply State.ext
    simp only [State.mix_op, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      afwWeights, hΔ, hΔ', smul_smul, hc, ← smul_add]
    congr 1
    calc σ.op + ((ρ.op - σ.op)⁺ + (((ε - T : ℝ) : ℂ)) • σ.op)
        = (σ.op + (ρ.op - σ.op)⁺) + (((ε - T : ℝ) : ℂ)) • σ.op := by rw [add_assoc]
      _ = (ρ.op + (ρ.op - σ.op)⁻) + (((ε - T : ℝ) : ℂ)) • σ.op := by rw [hkey]
      _ = ρ.op + ((((ε - T : ℝ) : ℂ)) • σ.op + (ρ.op - σ.op)⁻) := by
          rw [add_assoc, add_comm ((ρ.op - σ.op)⁻)]
  -- the two bounds on H(A|B)_ω
  have hup := condEntropy_mix_le (afwWeights ε) hp hsum ![ρ, Δ']
  have hlow := Wilde.Ch11.condEntropy_concave (afwWeights ε) hp hsum ![σ, Δ]
  rw [← hω] at hup
  have hw0 : afwWeights ε 0 = 1 / (1 + ε) := rfl
  have hw1 : afwWeights ε 1 = ε / (1 + ε) := rfl
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1] at hup hlow
  have hg := entropy_afwWeights hε
  have hΔb := abs_le.mp (Wilde.Ch11.abs_condEntropy_le_log_dim Δ)
  have hΔ'b := abs_le.mp (Wilde.Ch11.abs_condEntropy_le_log_dim Δ')
  have h1 : (0 : ℝ) < 1 + ε := by positivity
  have hcomb : (1 / (1 + ε)) * (σ.condVonNeumannEntropy - ρ.condVonNeumannEntropy)
      ≤ (ε / (1 + ε)) * (Δ'.condVonNeumannEntropy - Δ.condVonNeumannEntropy)
        + Real.entropy (afwWeights ε) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb h1.le
  have e1 : (1 + ε) * ((1 / (1 + ε)) * (σ.condVonNeumannEntropy - ρ.condVonNeumannEntropy))
      = σ.condVonNeumannEntropy - ρ.condVonNeumannEntropy := by
    field_simp
  have e2 : (1 + ε) * ((ε / (1 + ε)) * (Δ'.condVonNeumannEntropy - Δ.condVonNeumannEntropy)
        + Real.entropy (afwWeights ε))
      = ε * (Δ'.condVonNeumannEntropy - Δ.condVonNeumannEntropy)
        + (1 + ε) * Real.entropy (afwWeights ε) := by
    field_simp
  rw [e1, e2, hg] at hmul
  have hdiff : Δ'.condVonNeumannEntropy - Δ.condVonNeumannEntropy ≤ 2 * Real.log A.dim := by
    linarith [hΔb.1, hΔ'b.2]
  have hε2 := mul_le_mul_of_nonneg_left hdiff hε.le
  linarith

/-- `g₂(0) = 0`. -/
theorem g2_zero : g2 0 = 0 := by simp [g2]

/-- **Wilde Theorem 11.10.3 (AFW inequality), general-state clause, in nats**: if `T(ρ, σ) ≤ ε` then
`|H(A|B)_ρ − H(A|B)_σ| ≤ 2ε log dim H_A + g₂(ε)`. Stated for every `ε ≥ 0` (Wilde's `ε ∈ [0, 1]` is the
special case `theorem11_10_3_condEntropy`). -/
theorem abs_condEntropy_sub_le_of_traceDistance_le (ρ σ : State (A ⊗ B)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hT : ρ.traceDistance σ ≤ ε) :
    |ρ.condVonNeumannEntropy - σ.condVonNeumannEntropy| ≤ 2 * ε * Real.log A.dim + g2 ε := by
  rcases hε0.lt_or_eq with hε | hε
  · rw [abs_le]
    have h1 := condEntropy_sub_le_of_traceDistance_le ρ σ hε hT
    have h2 := condEntropy_sub_le_of_traceDistance_le σ ρ hε (by rwa [State.traceDistance_comm])
    constructor <;> linarith
  · subst hε
    have h0 : ρ.traceDistance σ = 0 := le_antisymm hT (State.traceDistance_nonneg ρ σ)
    have hρσ : ρ = σ := (State.traceDistance_eq_zero_iff ρ σ).mp h0
    subst hρσ
    simp [g2_zero]

/-- Wilde's form: `ε ∈ [0, 1]`. -/
theorem theorem11_10_3_condEntropy (ρ σ : State (A ⊗ B)) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hT : ρ.traceDistance σ ≤ ε) :
    |ρ.condVonNeumannEntropy - σ.condVonNeumannEntropy| ≤ 2 * ε * Real.log A.dim + g2 ε :=
  abs_condEntropy_sub_le_of_traceDistance_le ρ σ hε.1 hT

end Wilde.Ch11
