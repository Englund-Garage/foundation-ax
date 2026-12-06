/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.InnerProductSpace.CFC
import QITFoundation.Mathlib.CFCSpectral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Wilde.Ch11.Exercise11_8_6
import QITFoundation.R50.Wilde.Ch11.Theorem11_8_1

/-!
# Isometric compression of the relative entropy

Ported from upstream-Wilde (Apache-2.0) for the R50 rebuild of ax-foundations.

Wilde's steps A+B of the proof of Theorem 11.9.5 (§11.9.3): for an isometry `V : H → K`,
`D(ρ ‖ V† X V) ≤ D(V ρ V† ‖ X)` (`quantumRelativeEntropy_adjoint_conj_le`) — Theorem 11.8.1's
data-processing inequality for the two-outcome pinching `{Π, 1 − Π}`, `Π = V V†`, followed by the
block-diagonal splitting of the logarithm (`cfc_log_add_of_orthogonal_blocks`,
`quantumRelativeEntropy_add_of_orthogonal_blocks`) and Exercise 11.8.6's isometry invariance; and the
support transfer `hasSupportLE_of_conj_isometry` that its hypothesis needs.

This module imports chapter-11 items, so it lives in the chapter tier `Wilde/Ch11/` under
`namespace Wilde.Ch11`; it claims no roster item and is imported by the chapter files that use it.
-/

open ContinuousLinearMap
open scoped InnerProductSpace TensorProduct

namespace Wilde.Ch11

section Blocks
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- Block bookkeeping for a projection `P` and `Y = P * Y * P`: `P * Y = Y`, `Y * P = Y`. -/
theorem mul_eq_self_of_block {P Y : E →L[ℂ] E} (hP : IsIdempotentElem P) (hY : P * Y * P = Y) :
    P * Y = Y ∧ Y * P = Y := by
  constructor
  · calc P * Y = P * (P * Y * P) := by rw [hY]
      _ = (P * P) * Y * P := by simp only [mul_assoc]
      _ = P * Y * P := by rw [hP.eq]
      _ = Y := hY
  · calc Y * P = (P * Y * P) * P := by rw [hY]
      _ = P * Y * (P * P) := by simp only [mul_assoc]
      _ = P * Y * P := by rw [hP.eq]
      _ = Y := hY

/-- **`log` splits over orthogonal blocks** (`log 0 = 0`): for a star projection `P`, `Y₁ = P Y₁ P` and
`Y₂ = (1−P) Y₂ (1−P)` self-adjoint, `log(Y₁ + Y₂) = log Y₁ + log Y₂`. On an eigenvector `v` of `Y₁ + Y₂` with
eigenvalue `μ`, `P v` is an eigenvector of `Y₁` with eigenvalue `μ` and lies in `ker Y₂`, and symmetrically for
`(1−P) v`. -/
theorem cfc_log_add_of_orthogonal_blocks {P Y₁ Y₂ : E →L[ℂ] E} (hP : IsStarProjection P)
    (h₁ : IsSelfAdjoint Y₁) (h₂ : IsSelfAdjoint Y₂)
    (hY₁ : P * Y₁ * P = Y₁) (hY₂ : (1 - P) * Y₂ * (1 - P) = Y₂) :
    cfc Real.log (Y₁ + Y₂) = cfc Real.log Y₁ + cfc Real.log Y₂ := by
  have hsum : IsSelfAdjoint (Y₁ + Y₂) := h₁.add h₂
  set b := hsum.isSymmetric.eigenvectorBasis rfl
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, add_apply]
  set μ : ℝ := hsum.isSymmetric.eigenvalues rfl i
  have hev : (Y₁ + Y₂) (b i) = (μ : ℂ) • b i := hsum.isSymmetric.apply_eigenvectorBasis rfl i
  obtain ⟨hPY₁, hY₁P⟩ := mul_eq_self_of_block hP.isIdempotentElem hY₁
  obtain ⟨hQY₂, hY₂Q⟩ := mul_eq_self_of_block hP.isIdempotentElem.one_sub hY₂
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.isIdempotentElem.eq, sub_self]
  have hPY₂ : P * Y₂ = 0 := by rw [← hQY₂, ← mul_assoc, hPQ, zero_mul]
  have hQY₁ : (1 - P) * Y₁ = 0 := by rw [← hPY₁, ← mul_assoc, hQP, zero_mul]
  have hY₁Q : Y₁ * (1 - P) = 0 := by rw [← hY₁P, mul_assoc, hPQ, mul_zero]
  have hY₂P : Y₂ * P = 0 := by rw [← hY₂Q, mul_assoc, hQP, mul_zero]
  -- action on the two pieces of v
  have e1 : Y₁ (P (b i)) = (μ : ℂ) • P (b i) := by
    have : Y₁ (P (b i)) = P ((Y₁ + Y₂) (b i)) := by
      rw [add_apply, map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, hY₁P, hPY₁, hPY₂, zero_apply, add_zero]
    rw [this, hev, map_smul]
  have e2 : Y₂ ((1 - P) (b i)) = (μ : ℂ) • (1 - P) (b i) := by
    have : Y₂ ((1 - P) (b i)) = (1 - P) ((Y₁ + Y₂) (b i)) := by
      rw [add_apply, map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, hY₂Q, hQY₁, hQY₂, zero_apply, zero_add]
    rw [this, hev, map_smul]
  have z1 : Y₁ ((1 - P) (b i)) = ((0 : ℝ) : ℂ) • (1 - P) (b i) := by
    rw [← mul_apply_eq_comp, hY₁Q, zero_apply]; simp
  have z2 : Y₂ (P (b i)) = ((0 : ℝ) : ℂ) • P (b i) := by
    rw [← mul_apply_eq_comp, hY₂P, zero_apply]; simp
  have split : b i = P (b i) + (1 - P) (b i) := by
    rw [sub_apply,one_apply_eq_self, add_sub_cancel]
  rw [hsum.cfc_apply_smul_of_apply_eq_smul rfl hsum.continuousOn_log_spectrum hev]
  conv_rhs => rw [split, map_add, map_add]
  rw [h₁.cfc_apply_smul_of_apply_eq_smul rfl h₁.continuousOn_log_spectrum e1,
    h₁.cfc_apply_smul_of_apply_eq_smul rfl h₁.continuousOn_log_spectrum z1,
    h₂.cfc_apply_smul_of_apply_eq_smul rfl h₂.continuousOn_log_spectrum z2,
    h₂.cfc_apply_smul_of_apply_eq_smul rfl h₂.continuousOn_log_spectrum e2, Real.log_zero]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]
  rw [← smul_add, ← split]

/-- **`log Y₂` kills the `P`-block**: for `Y₂ = (1−P) Y₂ (1−P)` self-adjoint, `(log Y₂) * P = 0`. -/
theorem cfc_log_mul_eq_zero_of_block {P Y₂ : E →L[ℂ] E} (hP : IsStarProjection P) (h₂ : IsSelfAdjoint Y₂)
    (hY₂ : (1 - P) * Y₂ * (1 - P) = Y₂) : cfc Real.log Y₂ * P = 0 := by
  ext v
  obtain ⟨-, hY₂Q⟩ := mul_eq_self_of_block hP.isIdempotentElem.one_sub hY₂
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.isIdempotentElem.eq, sub_self]
  have z : Y₂ (P v) = ((0 : ℝ) : ℂ) • P v := by
    rw [← mul_apply_eq_comp, ← hY₂Q, mul_assoc, hQP, mul_zero, zero_apply]; simp
  rw [mul_apply_eq_comp, h₂.cfc_apply_smul_of_apply_eq_smul rfl h₂.continuousOn_log_spectrum z,
    Real.log_zero]
  simp

/-- **The relative entropy against a block-diagonal reference sees only the block carrying `ω`**: for
`ω = P ω P`, `Y₁ = P Y₁ P`, `Y₂ = (1−P) Y₂ (1−P)` (self-adjoint), `D(ω ‖ Y₁ + Y₂) = D(ω ‖ Y₁)`. -/
theorem quantumRelativeEntropy_add_of_orthogonal_blocks {P ω Y₁ Y₂ : E →L[ℂ] E} (hP : IsStarProjection P)
    (hω : P * ω * P = ω) (h₁ : IsSelfAdjoint Y₁) (h₂ : IsSelfAdjoint Y₂)
    (hY₁ : P * Y₁ * P = Y₁) (hY₂ : (1 - P) * Y₂ * (1 - P) = Y₂) :
    ω.quantumRelativeEntropy (Y₁ + Y₂) = ω.quantumRelativeEntropy Y₁ := by
  rw [quantumRelativeEntropy_def, quantumRelativeEntropy_def, cfc_log_add_of_orthogonal_blocks hP h₁ h₂ hY₁ hY₂]
  have hz : (cfc Real.log Y₂ : E →L[ℂ] E) * ω = 0 := by
    rw [← hω, ← mul_assoc, ← mul_assoc, cfc_log_mul_eq_zero_of_block hP h₂ hY₂, zero_mul, zero_mul]
  have ht : LinearMap.trace ℂ E ((cfc Real.log Y₂ : E →L[ℂ] E).toLinearMap ∘ₗ ω.toLinearMap) = 0 := by
    rw [← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.mul_def, hz,
      ContinuousLinearMap.toLinearMap_zero, map_zero]
  rw [ContinuousLinearMap.toLinearMap_add, LinearMap.add_comp, map_add, ht, add_zero]

end Blocks

section Compression
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]
  [IsScalarTower ℝ ℂ (H →L[ℂ] H)] [IsScalarTower ℝ ℂ (K →L[ℂ] K)]

set_option synthInstance.maxHeartbeats 50000 in
/-- **Relative entropy under isometric compression** (Wilde's steps "monotonicity under the pinching
`Π · Π + (1−Π) · (1−Π)`" and "invariance under isometries" as one lemma): for an isometry `V : H → K`, a positive
`ρ` on `H` and a positive `X` on `K` with `supp(VρV†) ⊆ supp X`, `D(ρ ‖ V†XV) ≤ D(VρV† ‖ X)`. -/
theorem quantumRelativeEntropy_adjoint_conj_le {V : H →L[ℂ] K} (hV : adjoint V ∘L V = 1)
    {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive) {X : K →L[ℂ] K} (hX : X.IsPositive)
    (hsupp : HasSupportLE (V ∘L ρ ∘L adjoint V) X) :
    ρ.quantumRelativeEntropy (adjoint V ∘L X ∘L V) ≤ (V ∘L ρ ∘L adjoint V).quantumRelativeEntropy X := by
  have : IsScalarTower ℝ ℂ (K ⊗[ℂ] EuclideanSpace ℂ Bool →L[ℂ] K ⊗[ℂ] EuclideanSpace ℂ Bool) :=
    ⟨fun r c x => by
      show ((r : ℂ) * c) • x = ((r : ℂ)) • c • x
      exact mul_smul (r : ℂ) c x⟩
  set Pv : K →L[ℂ] K := V ∘L adjoint V with hPvdef
  have hPvV : Pv ∘L V = V := by
    rw [hPvdef, ContinuousLinearMap.comp_assoc, hV, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hVPv : adjoint V ∘L Pv = adjoint V := by
    rw [hPvdef, ← ContinuousLinearMap.comp_assoc, hV, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hPv : IsStarProjection Pv := by
    constructor
    · show Pv * Pv = Pv
      rw [ContinuousLinearMap.mul_def]; conv_lhs => rw [hPvdef]
      rw [ContinuousLinearMap.comp_assoc, hVPv]
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hPvdef, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
  have hQV : (1 - Pv) ∘L V = 0 := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hPvV, sub_self]
  -- the two-outcome pinching as a Kraus family
  let Ek : Bool → K →L[ℂ] K := fun b => cond b Pv (1 - Pv)
  have hEk : (∑ b, adjoint (Ek b) ∘L Ek b) = 1 := by
    have key : ∀ Q : K →L[ℂ] K, IsStarProjection Q → adjoint Q ∘L Q = Q := fun Q hQ => by
      rw [hQ.isSelfAdjoint.adjoint_eq, ← ContinuousLinearMap.mul_def]; exact hQ.isIdempotentElem
    rw [Fintype.sum_bool]; show adjoint Pv ∘L Pv + adjoint (1 - Pv) ∘L (1 - Pv) = 1
    rw [key _ hPv, key _ hPv.one_sub]; abel
  have hω : (V ∘L ρ ∘L adjoint V).IsPositive := hρ.conj_adjoint V
  have hdpi := Wilde.Ch11.quantumRelativeEntropy_krausSum_le Ek hEk hω hX hsupp
  set ω : K →L[ℂ] K := V ∘L ρ ∘L adjoint V with hωdef
  -- pinching fixes VρV† and block-decomposes X
  have hPω : Pv ∘L ω = ω := by
    rw [hωdef, ← ContinuousLinearMap.comp_assoc, hPvV]
  have hωP : ω ∘L Pv = ω := by
    rw [hωdef, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hVPv]
  have hQω : (1 - Pv) ∘L ω = 0 := by
    rw [hωdef, ← ContinuousLinearMap.comp_assoc, hQV, ContinuousLinearMap.zero_comp]
  have hω_eq : krausSumₗ Ek ω = ω := by
    rw [krausSumₗ_apply, Fintype.sum_bool]
    show Pv ∘L ω ∘L adjoint Pv + (1 - Pv) ∘L ω ∘L adjoint (1 - Pv) = ω
    rw [hPv.isSelfAdjoint.adjoint_eq, hPv.one_sub.isSelfAdjoint.adjoint_eq, hωP, hPω,
      ← ContinuousLinearMap.comp_assoc, hQω, ContinuousLinearMap.zero_comp, add_zero]
  have hX_eq : krausSumₗ Ek X = Pv * X * Pv + (1 - Pv) * X * (1 - Pv) := by
    rw [krausSumₗ_apply, Fintype.sum_bool]
    show Pv ∘L X ∘L adjoint Pv + (1 - Pv) ∘L X ∘L adjoint (1 - Pv) = _
    rw [hPv.isSelfAdjoint.adjoint_eq, hPv.one_sub.isSelfAdjoint.adjoint_eq]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  rw [hω_eq, hX_eq] at hdpi
  have hωblk : Pv * ω * Pv = ω := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hPω, hωP]
  have hblk := quantumRelativeEntropy_add_of_orthogonal_blocks (ω := ω) (Y₁ := Pv * X * Pv)
    (Y₂ := (1 - Pv) * X * (1 - Pv)) hPv hωblk
    (by rw [IsSelfAdjoint, star_mul, star_mul, hPv.isSelfAdjoint.star_eq, hX.isSelfAdjoint.star_eq, mul_assoc])
    (by rw [IsSelfAdjoint, star_mul, star_mul, hPv.one_sub.isSelfAdjoint.star_eq, hX.isSelfAdjoint.star_eq,
      mul_assoc])
    (by rw [← mul_assoc, ← mul_assoc, hPv.isIdempotentElem.eq, mul_assoc, mul_assoc, hPv.isIdempotentElem.eq,
      ← mul_assoc])
    (by rw [← mul_assoc, ← mul_assoc, hPv.one_sub.isIdempotentElem.eq, mul_assoc, mul_assoc,
      hPv.one_sub.isIdempotentElem.eq, ← mul_assoc])
  rw [hblk] at hdpi
  -- Π X Π = V (V† X V) V†, and the isometry invariance
  have hPXP : Pv * X * Pv = V ∘L (adjoint V ∘L X ∘L V) ∘L adjoint V := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hPvdef]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hPXP] at hdpi
  have hinv := Wilde.Ch11.quantumRelativeEntropy_conj_isometry' hV hρ.isSelfAdjoint
    (show IsSelfAdjoint (adjoint V ∘L X ∘L V) by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hX.isSelfAdjoint.adjoint_eq,
        ContinuousLinearMap.comp_assoc])
  rw [hinv] at hdpi
  exact hdpi

end Compression

section SupportTransfer

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
/-- **The support condition pulls back along an isometry**: `supp(VρV†) ⊆ supp X` gives `supp ρ ⊆ supp(V†XV)`. -/
theorem hasSupportLE_of_conj_isometry {V : H →L[ℂ] K} (hV : adjoint V ∘L V = 1) {ρ : H →L[ℂ] H}
    {X : K →L[ℂ] K} (hX : X.IsPositive) (h : HasSupportLE (V ∘L ρ ∘L adjoint V) X) :
    HasSupportLE ρ (adjoint V ∘L X ∘L V) := by
  intro v hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
  have h1 : RCLike.re ⟪V v, X (V v)⟫_ℂ = 0 := by
    have : ⟪V v, X (V v)⟫_ℂ = ⟪v, (adjoint V ∘L X ∘L V) v⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [this, hv, inner_zero_right]; simp
  have h2 : X (V v) = 0 :=
    apply_eq_zero_of_re_inner_self_eq_zero (ContinuousLinearMap.nonneg_iff_isPositive.mpr hX) h1
  have h3 : (V ∘L ρ ∘L adjoint V) (V v) = 0 :=
    h (LinearMap.mem_ker.mpr (by rw [ContinuousLinearMap.coe_coe]; exact h2))
  have h4 : V (ρ v) = 0 := by
    have := h3
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply (adjoint V) V, hV, one_apply_eq_self] at this
    exact this
  have h5 : (adjoint V ∘L V) (ρ v) = 0 := by rw [ContinuousLinearMap.comp_apply, h4, map_zero]
  rwa [hV, one_apply_eq_self] at h5

end SupportTransfer

end Wilde.Ch11
