/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import QITFoundation.API.Entropy
import ToMathlib.Analysis.InnerProductSpace.CFCTensor
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import AxQM.Postulates.API.Qudit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.API.SquareRootMeasurement
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Ch11.Exercise11_9_8
import QITFoundation.R50.Wilde.Ch11.GammaDilation
import QITFoundation.R50.Wilde.Ch11.IsometricCompression
import QITFoundation.R50.Wilde.Ch11.MeasuredCQKraus
import QITFoundation.R50.Wilde.Ch11.MeasuredCQMarginal
import QITFoundation.R50.Wilde.Ch11.MeasurementChannelBound
import QITFoundation.R50.Wilde.Ch11.Proposition11_8_2
import QITFoundation.R50.Wilde.Ch11.RankOneMarginal
import QITFoundation.R50.Wilde.Ch11.RelativeEntropyLog
import QITFoundation.R50.Wilde.Ch11.RelativeEntropyScaling
import QITFoundation.R50.Wilde.Ch11.Theorem11_8_1
import QITFoundation.R50.Wilde.Core.KrausSupport
import QITFoundation.R50.Wilde.Core.MeasurementKraus
import QITFoundation.R50.Wilde.Core.SupportMarginal

/-!
# Wilde Theorem 11.9.5 — Uncertainty Principle with Quantum Memory; Exercise 11.9.7

Wilde, *Quantum Information Theory* (2nd ed.), Theorem 11.9.5 (thm-qie:EURQSI) and Exercise 11.9.7; the
proof body ((eq-ie:alt-unc-rel), (eq-qie:ent-unc-rewrite-1), (eq-qie:ent-unc-rewrite-2),
(eq-qie:ent-unc-proof-step-3)).

**Statement (Wilde).** Alice and Bob share `ρ_AB`; Alice performs either of the POVMs `{Λˣ}` or `{Γᶻ}` on `A`,
at least one of them rank one. Then `H(X|B)_σ + H(Z|B)_τ ≥ log(1/c) + H(A|B)_ρ`, `c = max_{x,z} ‖√Λˣ √Γᶻ‖²_∞`,
with `σ_XB`, `τ_ZB` the measured cq states ((eq-ie:EURQM-1st-state), (eq-ie:EURQM-2nd-state)).

**Standing hypotheses.** `A`, `B` finite-dimensional systems; POVMs with `r` outcomes; `c` as
`Wilde.Ch11.incompat` on the square-root measurements `Measurement.ofPOVM`; entropies in nats; a rank-one
POVM is one whose elements are `rankOne v v` (`v` not necessarily a unit vector, and `v = 0` allowed, so the
predicate reads "rank ≤ 1" and the theorem proved is at least as strong as Wilde's). Both POVMs are indexed by one
`Fin r`, and `A`, `B` share a universe (`UncertaintyWithMemory` quantifies memories over `A`'s universe).

**Route (Wilde's, without the purification).** Wilde proves (eq-ie:alt-unc-rel) `H(X|B)_σ + H(Z|E)_ω ≥ log(1/c)`
for a purification `φ_ABE` and leaves "alt-unc-rel ⇒ theorem for rank-one `Γ`" as Exercise 11.9.7. His proof
body rewrites alt-unc-rel through the duality `H(Z|E)_ω = −H(Z|Z'AB)_ω` (Exercise 11.5.3) into
(eq-qie:ent-unc-rewrite-1) `−H(Z|Z'AB)_ω ≥ log(1/c) − H(X|B)_σ` and never uses `E` again. `eur_memory_core`
IS that chain, for arbitrary POVMs: Exercise 11.8.3's `H(·|·) = −D(· ‖ 1 ⊗ ·)` on both sides, the isometric
compression `D(ρ ‖ V†XV) ≤ D(VρV† ‖ X)` (`Wilde.Ch11.quantumRelativeEntropy_adjoint_conj_le`), the explicit
`V†(1_Z ⊗ ω_{Z'AB})V = ∑ᶻ (Γᶻ⊗1)ρ(Γᶻ⊗1)`, Theorem 11.8.1's data-processing inequality for the Λ-measurement
channel as a Kraus family `E ⊗ F → X ⊗ F` (`Wilde.Core.measKraus`), the channel-level operator bound
`Wilde.Ch11.measKraus_conj_sum_le` (`√Γᶻ Λˣ √Γᶻ = |√Γᶻ√Λˣ|² ≤ c·1`), the support-aware Proposition 11.8.2 and
the scaling `D(σ ‖ c·X) = D(σ ‖ X) − log c`. `exercise11_9_7` is the exercise with the antecedent in the
`Z'AB` form: rank one gives `H(Z'AB)_ω = H(ZB)_τ` (`gammaDilated_reducedRight_vonNeumannEntropy`), hence
`−H(Z|Z'AB)_ω = H(Z|B)_τ − H(A|B)_ρ`. `theorem11_9_5` is `UncertaintyWithMemory A r` (Exercise 11.9.8's
statement of the theorem, `Γ` rank one); `theorem11_9_5_either` carries Wilde's hypothesis verbatim ("at least
one of `Λ`, `Γ` rank one") through `incompat_comm`.

**Non-vacuity.** Every orthonormal-basis POVM is rank one (`isRankOne_ofOrthonormalBasis`), so
`theorem11_9_5_ofOrthonormalBasis` applies at every state and every second POVM.

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Ch11/Theorem11_9_5.lean` (Apache-2.0) for the R50 rebuild.
The source's qubit witnesses (`theorem11_9_5_qubit_basis`, `regBasis2_isRankOne`, `coarseQubitPOVM`,
`coarseQubitPOVM_not_rankOne`, `coarseQubitPOVM_pair_not_rankOne`) are not needed by any listed declaration
and are not ported.
-/

open AxQM ContinuousLinearMap InnerProductSpace
open scoped TensorProduct InnerProductSpace


universe u

namespace Wilde.Ch11

variable {A B : QSystem} {r : ℕ}

/-- `c > 0`: if every `√Λˣ √Γᶻ` vanished, completeness of `Λ` would force every `√Γᶻ` to vanish, and
completeness of `Γ` would then give `1 = 0` on a nontrivial space. -/
theorem incompat_pos (mΛ mΓ : Measurement (Fin r) A) [Nontrivial A.space] :
    0 < incompat mΛ mΓ := by
  by_contra h
  push Not at h
  have hzero : ∀ x z, mΛ.op x ∘L mΓ.op z = 0 := by
    intro x z
    have h1 : ‖mΛ.op x ∘L mΓ.op z‖ ^ 2 ≤ incompat mΛ mΓ := by
      unfold incompat
      refine le_trans ?_ (le_ciSup (Set.finite_range
        (fun x : Fin r => ⨆ z : Fin r, ‖(mΛ.op x).comp (mΓ.op z)‖ ^ 2)).bddAbove x)
      exact le_ciSup (Set.finite_range (fun z : Fin r => ‖(mΛ.op x).comp (mΓ.op z)‖ ^ 2)).bddAbove z
    have h2 : ‖mΛ.op x ∘L mΓ.op z‖ ^ 2 = 0 := le_antisymm (h1.trans h) (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have hΓ : ∀ z, mΓ.op z = 0 := by
    intro z
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 : mΓ.op z v = (∑ x, adjoint (mΛ.op x) ∘L mΛ.op x) (mΓ.op z v) := by
      rw [mΛ.complete, _root_.one_apply_eq_self]
    rw [h1, _root_.sum_apply, _root_.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h2 := congrArg (fun T : A.space →L[ℂ] A.space => T v) (hzero x z)
    simp only [ContinuousLinearMap.comp_apply, _root_.zero_apply] at h2
    rw [ContinuousLinearMap.comp_apply, h2, map_zero]
  have h1 : (1 : A.space →L[ℂ] A.space) = 0 := by
    rw [← mΓ.complete]
    simp [hΓ]
  obtain ⟨v, hv⟩ := exists_ne (0 : A.space)
  have := congrArg (fun T : A.space →L[ℂ] A.space => T v) h1
  simp only [_root_.one_apply_eq_self, _root_.zero_apply] at this
  exact hv this

/-- The operators of a square-root measurement are self-adjoint. -/
theorem isSelfAdjoint_ofPOVM_op (P : POVM (Fin r) ℂ A.space) (x : Fin r) :
    IsSelfAdjoint ((Measurement.ofPOVM P).op x) := by
  rw [Measurement.ofPOVM_op]
  exact IsSelfAdjoint.cfc

theorem adjoint_ofPOVM_op (P : POVM (Fin r) ℂ A.space) (x : Fin r) :
    adjoint ((Measurement.ofPOVM P).op x) = (Measurement.ofPOVM P).op x := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (isSelfAdjoint_ofPOVM_op P x).star_eq

/-- Two finite suprema over `Fin r` commute in `ℝ` (conditionally complete, so not `iSup_comm`). -/
theorem iSup_iSup_comm_fin (f : Fin r → Fin r → ℝ) : (⨆ x, ⨆ z, f x z) = ⨆ z, ⨆ x, f x z := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    apply le_antisymm
    · refine ciSup_le fun x ↦ ciSup_le fun z ↦ ?_
      exact le_trans (le_ciSup (Set.finite_range fun x' => f x' z).bddAbove x)
        (le_ciSup (Set.finite_range fun z' => ⨆ x', f x' z').bddAbove z)
    · refine ciSup_le fun z ↦ ciSup_le fun x ↦ ?_
      exact le_trans (le_ciSup (Set.finite_range fun z' => f x z').bddAbove z)
        (le_ciSup (Set.finite_range fun x' => ⨆ z', f x' z').bddAbove x)

/-- `c` is symmetric in the two measurements: `‖√Λˣ √Γᶻ‖ = ‖√Γᶻ √Λˣ‖` (adjoints, self-adjoint operators). -/
theorem incompat_comm (Λ Γ : POVM (Fin r) ℂ A.space) :
    incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ)
      = incompat (Measurement.ofPOVM Γ) (Measurement.ofPOVM Λ) := by
  unfold incompat
  refine (iSup_iSup_comm_fin (fun x z : Fin r =>
    ‖((Measurement.ofPOVM Λ).op x).comp ((Measurement.ofPOVM Γ).op z)‖ ^ 2)).trans ?_
  refine iSup_congr fun z ↦ iSup_congr fun x ↦ ?_
  congr 1
  rw [← LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℂ)),
    ContinuousLinearMap.adjoint_comp, adjoint_ofPOVM_op, adjoint_ofPOVM_op]

/-- The Γ-pinched operator `∑ₖ (Γₖ ⊗ 1) ρ (Γₖ ⊗ 1)`, `Γₖ = Mₖ Mₖ` for the self-adjoint square-root
measurement operators (Wilde's `∑_z (⟨z| ⊗ √Γ^z) ω_{Z'AB} (|z⟩ ⊗ √Γ^z)` after the compression). -/
noncomputable def gammaPinched (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    (A ⊗ B).space →L[ℂ] (A ⊗ B).space :=
  ∑ k, TensorProduct.mapL (m.op k ∘L m.op k) (1 : B.space →L[ℂ] B.space) ∘L ρ.op
    ∘L TensorProduct.mapL (m.op k ∘L m.op k) (1 : B.space →L[ℂ] B.space)

/-- The Λ-measurement channel's Kraus family (`Wilde.Core.measKraus`) at the corpus's carriers: the register basis
`regBasis r` on `qudit r` and the standard basis of `A`. -/
noncomputable def measKrausQ (m : Measurement (Fin r) A) (B : QSystem) :
    Fin r × Fin (Module.finrank ℂ A.space) → (A ⊗ B).space →L[ℂ] (qudit r ⊗ B).space :=
  Wilde.Core.measKraus (F := B.space) (regBasis r) (stdOrthonormalBasis ℂ A.space) m.op

/-- `measuredCQ_op` restated with `measKrausQ` (the two spell the register basis differently; the bridge is by
unfolding `regBasis`). -/
theorem measuredCQ_op_reg (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    (measuredCQ m ρ).op = krausSumₗ (measKrausQ m B) ρ.op :=
  measuredCQ_op m ρ

theorem sum_adjoint_measKrausQ_comp (m : Measurement (Fin r) A) (B : QSystem) :
    ∑ xi, adjoint (measKrausQ m B xi) ∘L measKrausQ m B xi = 1 :=
  Wilde.Core.sum_adjoint_measKraus_comp _ _ _ m.complete

/-- **(E5)** The compression of `1_Z ⊗ ω_{Z'AB}` by the Γ-isometry is the Γ-pinched operator. -/
theorem adjoint_gammaIsometry_conj_eq_gammaPinched (Γ : POVM (Fin r) ℂ A.space) (ρ : State (A ⊗ B)) :
    adjoint (gammaIsometry (Measurement.ofPOVM Γ) B)
        ∘L TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
            (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.op
        ∘L gammaIsometry (Measurement.ofPOVM Γ) B
      = gammaPinched (Measurement.ofPOVM Γ) ρ := by
  rw [adjoint_gammaIsometry_conj_mapL_one_reducedRight, gammaPinched]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adjoint_ofPOVM_op]
  erw [TensorProduct.mapL_adjoint]
  rw [ContinuousLinearMap.adjoint_comp, adjoint_ofPOVM_op,
    ← ContinuousLinearMap.star_eq_adjoint (1 : B.space →L[ℂ] B.space), star_one]
  rfl

theorem gammaPinched_isPositive (Γ : POVM (Fin r) ℂ A.space) (ρ : State (A ⊗ B)) :
    (gammaPinched (Measurement.ofPOVM Γ) ρ).IsPositive := by
  rw [← adjoint_gammaIsometry_conj_eq_gammaPinched]
  have hX : (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
      (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.op).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (TensorProduct.mapL_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.isDensity.isPositive))
  exact hX.adjoint_conj (gammaIsometry (Measurement.ofPOVM Γ) B)

theorem hasSupportLE_gammaPinched (Γ : POVM (Fin r) ℂ A.space) (ρ : State (A ⊗ B)) :
    HasSupportLE ρ.op (gammaPinched (Measurement.ofPOVM Γ) ρ) := by
  rw [← adjoint_gammaIsometry_conj_eq_gammaPinched]
  have hX : (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
      (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.op).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (TensorProduct.mapL_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.isDensity.isPositive))
  exact Wilde.Ch11.hasSupportLE_of_conj_isometry (adjoint_gammaIsometry_comp_self _ B) hX
    (State.hasSupportLE_mapL_one_reducedRight (gammaDilated (Measurement.ofPOVM Γ) ρ))

/-- A state on `A ⊗ B` forces `A` nontrivial (`dim(A ⊗ B) = dim A · dim B > 0`). -/
theorem nontrivial_left_of_state (ρ : State (A ⊗ B)) : Nontrivial A.space := by
  have hAB : Nontrivial (A ⊗ B : QSystem).space := State.nontrivial_space ρ
  have h1 : 0 < Module.finrank ℂ (A ⊗ B : QSystem).space := Module.finrank_pos_iff.mpr hAB
  have h2 : Module.finrank ℂ (A ⊗ B : QSystem).space
      = Module.finrank ℂ A.space * Module.finrank ℂ B.space := Module.finrank_tensorProduct
  rw [h2] at h1
  exact Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at h1; exact lt_irrefl 0 h1)

/-- A POVM on a nontrivial space has at least one outcome (else completeness reads `0 = 1`). -/
theorem nonempty_fin_of_povm (P : POVM (Fin r) ℂ A.space) [Nontrivial A.space] : Nonempty (Fin r) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exfalso
    subst hr
    have h1 := (Measurement.ofPOVM P).complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    obtain ⟨v, hv⟩ := exists_ne (0 : A.space)
    have := congrArg (fun T : A.space →L[ℂ] A.space => T v) h1
    simp only [_root_.one_apply_eq_self, _root_.zero_apply] at this
    exact hv this.symm
  · exact ⟨⟨0, hr⟩⟩

/-- **(E4)** Data processing under the Λ-measurement channel (Theorem 11.8.1 for a Kraus family):
`D(σ_XB ‖ M(σ₀)) ≤ D(ρ_AB ‖ σ₀)` with `σ₀` the Γ-pinched operator. -/
theorem relEnt_measured_le_pinched (ρ : State (A ⊗ B)) (Λ Γ : POVM (Fin r) ℂ A.space) :
    quantumRelativeEntropy (measuredCQ (Measurement.ofPOVM Λ) ρ).op
        (krausSumₗ (measKrausQ (Measurement.ofPOVM Λ) B) (gammaPinched (Measurement.ofPOVM Γ) ρ))
      ≤ quantumRelativeEntropy ρ.op (gammaPinched (Measurement.ofPOVM Γ) ρ) := by
  have hA : Nontrivial A.space := nontrivial_left_of_state ρ
  have : Nonempty (Fin r) := nonempty_fin_of_povm Λ
  have : Nonempty (Fin (Module.finrank ℂ A.space)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have i2 := Wilde.Ch11.isScalarTower_real_complex_clm (A ⊗ B : QSystem).space
  have i4 := Wilde.Ch11.isScalarTower_real_complex_clm
    ((qudit r ⊗ B : QSystem).space ⊗[ℂ] EuclideanSpace ℂ (Fin r × Fin (Module.finrank ℂ A.space)))
  rw [measuredCQ_op_reg]
  exact Wilde.Ch11.quantumRelativeEntropy_krausSum_le _ (sum_adjoint_measKrausQ_comp _ B)
    ρ.isDensity.isPositive (gammaPinched_isPositive Γ ρ) (hasSupportLE_gammaPinched Γ ρ)

/-- **(E6)** Isometric compression: `D(ρ_AB ‖ σ₀) ≤ D(ω_{ZZ'AB} ‖ 1_Z ⊗ ω_{Z'AB})` where
`σ₀ = V†(1 ⊗ ω_{Z'AB})V` is the Γ-pinched operator. -/
theorem relEnt_pinched_le_dilated (ρ : State (A ⊗ B)) (Γ : POVM (Fin r) ℂ A.space) :
    quantumRelativeEntropy ρ.op (gammaPinched (Measurement.ofPOVM Γ) ρ)
      ≤ quantumRelativeEntropy (gammaDilated (Measurement.ofPOVM Γ) ρ).op
        (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
          (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.op) := by
  have i2 := Wilde.Ch11.isScalarTower_real_complex_clm (A ⊗ B : QSystem).space
  have i3 := Wilde.Ch11.isScalarTower_real_complex_clm (qudit r ⊗ (qudit r ⊗ (A ⊗ B)) : QSystem).space
  have hX : (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
      (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.op).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (TensorProduct.mapL_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.isDensity.isPositive))
  rw [← adjoint_gammaIsometry_conj_eq_gammaPinched]
  exact Wilde.Ch11.quantumRelativeEntropy_adjoint_conj_le (adjoint_gammaIsometry_comp_self _ B)
    ρ.isDensity.isPositive hX
    (State.hasSupportLE_mapL_one_reducedRight (gammaDilated (Measurement.ofPOVM Γ) ρ))

/-- **(E4)+(E6)+(E7)**: `D(σ_XB ‖ M(σ₀)) ≤ −H(Z|Z'AB)_ω`. -/
theorem core_right (ρ : State (A ⊗ B)) (Λ Γ : POVM (Fin r) ℂ A.space) :
    quantumRelativeEntropy (measuredCQ (Measurement.ofPOVM Λ) ρ).op
        (krausSumₗ (measKrausQ (Measurement.ofPOVM Λ) B) (gammaPinched (Measurement.ofPOVM Γ) ρ))
      ≤ -(gammaDilated (Measurement.ofPOVM Γ) ρ).condVonNeumannEntropy := by
  have E4 := relEnt_measured_le_pinched ρ Λ Γ
  have E6 := relEnt_pinched_le_dilated ρ Γ
  have E7 : (gammaDilated (Measurement.ofPOVM Γ) ρ).condVonNeumannEntropy
      = -quantumRelativeEntropy (gammaDilated (Measurement.ofPOVM Γ) ρ).op
        (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
          (gammaDilated (Measurement.ofPOVM Γ) ρ).reducedRight.op) :=
    Wilde.Ch11.condEntropy_eq_neg_quantumRelativeEntropy_mapL_one (gammaDilated (Measurement.ofPOVM Γ) ρ)
  linarith

/-- **(E1)+(E2)+(E3)+(v)**: `log(1/c) − H(X|B)_σ ≤ D(σ_XB ‖ M(σ₀))` — Exercise 11.8.3 on `σ`, the scaling,
the operator bound and the support-aware Proposition 11.8.2. -/
theorem core_left (ρ : State (A ⊗ B)) (Λ Γ : POVM (Fin r) ℂ A.space) :
    Real.log (1 / incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ))
        - (measuredCQ (Measurement.ofPOVM Λ) ρ).condVonNeumannEntropy
      ≤ quantumRelativeEntropy (measuredCQ (Measurement.ofPOVM Λ) ρ).op
        (krausSumₗ (measKrausQ (Measurement.ofPOVM Λ) B) (gammaPinched (Measurement.ofPOVM Γ) ρ)) := by
  have hA : Nontrivial A.space := nontrivial_left_of_state ρ
  have i1 := Wilde.Ch11.isScalarTower_real_complex_clm (qudit r ⊗ B : QSystem).space
  have hcpos : 0 < incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ) := incompat_pos _ _
  have hσB : (measuredCQ (Measurement.ofPOVM Λ) ρ).reducedRight = ρ.reducedRight :=
    measuredCQ_reducedRight _ ρ
  have hσpos : (measuredCQ (Measurement.ofPOVM Λ) ρ).op.IsPositive :=
    (measuredCQ (Measurement.ofPOVM Λ) ρ).isDensity.isPositive
  have hone : (0 : (qudit r).space →L[ℂ] (qudit r).space) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have h1ρB : (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space)
      ρ.reducedRight.op).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp
      (TensorProduct.mapL_nonneg hone
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr ρ.reducedRight.isDensity.isPositive))
  -- (E1)
  have E1 : (measuredCQ (Measurement.ofPOVM Λ) ρ).condVonNeumannEntropy
      = -quantumRelativeEntropy (measuredCQ (Measurement.ofPOVM Λ) ρ).op
          (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space) ρ.reducedRight.op) := by
    rw [Wilde.Ch11.condEntropy_eq_neg_quantumRelativeEntropy_mapL_one, hσB]
  have hsuppσ : HasSupportLE (measuredCQ (Measurement.ofPOVM Λ) ρ).op
      (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space) ρ.reducedRight.op) := by
    have h := State.hasSupportLE_mapL_one_reducedRight (measuredCQ (Measurement.ofPOVM Λ) ρ)
    rwa [hσB] at h
  -- (E2)
  have E2 := Wilde.Ch11.quantumRelativeEntropy_ofReal_smul_right_of_hasSupportLE hσpos h1ρB hsuppσ hcpos
  rw [(measuredCQ (Measurement.ofPOVM Λ) ρ).isDensity.trace_eq_one] at E2
  simp only [RCLike.one_re, one_mul] at E2
  have E2' : quantumRelativeEntropy (measuredCQ (Measurement.ofPOVM Λ) ρ).op
      ((incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ) : ℂ)
        • TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space) ρ.reducedRight.op)
      = quantumRelativeEntropy (measuredCQ (Measurement.ofPOVM Λ) ρ).op
          (TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space) ρ.reducedRight.op)
        - Real.log (incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ)) := E2
  clear E2
  -- (v): the operator bound
  have hsa : ∀ k, adjoint ((Measurement.ofPOVM Γ).op k) = (Measurement.ofPOVM Γ).op k :=
    adjoint_ofPOVM_op Γ
  have hΓc : ∑ k, (Measurement.ofPOVM Γ).op k ∘L (Measurement.ofPOVM Γ).op k = 1 := by
    have := (Measurement.ofPOVM Γ).complete
    simp_rw [hsa] at this
    exact this
  have hc' : ∀ x k, ‖(Measurement.ofPOVM Λ).op x ∘L (Measurement.ofPOVM Γ).op k‖ ^ 2
      ≤ incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ) := by
    intro x k
    unfold incompat
    refine le_trans ?_ (le_ciSup (Set.finite_range
      (fun x : Fin r => ⨆ z : Fin r,
        ‖((Measurement.ofPOVM Λ).op x).comp ((Measurement.ofPOVM Γ).op z)‖ ^ 2)).bddAbove x)
    exact le_ciSup (Set.finite_range (fun z : Fin r =>
      ‖((Measurement.ofPOVM Λ).op x).comp ((Measurement.ofPOVM Γ).op z)‖ ^ 2)).bddAbove k
  have horder : krausSumₗ (measKrausQ (Measurement.ofPOVM Λ) B) (gammaPinched (Measurement.ofPOVM Γ) ρ)
      ≤ (incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ) : ℂ)
        • TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space) ρ.reducedRight.op :=
    Wilde.Ch11.measKraus_conj_sum_le (regBasis r) (stdOrthonormalBasis ℂ A.space)
      (Measurement.ofPOVM Λ).op (Measurement.ofPOVM Γ).op (isSelfAdjoint_ofPOVM_op Γ)
      (isSelfAdjoint_ofPOVM_op Λ) hΓc hc' ρ.op ρ.isDensity.isPositive
  -- (E3)
  have hsuppMσ : HasSupportLE (measuredCQ (Measurement.ofPOVM Λ) ρ).op
      (krausSumₗ (measKrausQ (Measurement.ofPOVM Λ) B) (gammaPinched (Measurement.ofPOVM Γ) ρ)) := by
    rw [measuredCQ_op_reg]
    exact Wilde.Core.hasSupportLE_krausSumₗ _ (gammaPinched_isPositive Γ ρ) (hasSupportLE_gammaPinched Γ ρ)
  have hcXpos : ((incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ) : ℂ)
      • TensorProduct.mapL (1 : (qudit r).space →L[ℂ] (qudit r).space) ρ.reducedRight.op).IsPositive :=
    h1ρB.smul_of_nonneg (by exact_mod_cast hcpos.le)
  have E3 := Wilde.Ch11.quantumRelativeEntropy_le_of_le_right_of_hasSupportLE hσpos
    (krausSumₗ_isPositive _ (gammaPinched_isPositive Γ ρ)) hcXpos horder hsuppMσ
  rw [one_div, Real.log_inv]
  linarith [E1, E2', E3]

/-- **The core of Wilde's proof of Theorem 11.9.5**, for ARBITRARY POVMs: (eq-qie:ent-unc-rewrite-1),
`−H(Z|Z'AB)_ω ≥ log(1/c) − H(X|B)_σ`, with `ω = V ρ V†` the Γ-dilated state (Wilde's
(eq-ie:alt-unc-rel) `H(X|B)_σ + H(Z|E)_ω ≥ log(1/c)` reads this way through the duality
`H(Z|E) = −H(Z|Z'AB)` of Exercise 11.5.3; the purifying system `E` is not needed for the rest). -/
theorem eur_memory_core (ρ : State (A ⊗ B)) (Λ Γ : POVM (Fin r) ℂ A.space) :
    Real.log (1 / incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ))
      ≤ (measuredCQ (Measurement.ofPOVM Λ) ρ).condVonNeumannEntropy
        - (gammaDilated (Measurement.ofPOVM Γ) ρ).condVonNeumannEntropy := by
  have h1 := core_left ρ Λ Γ
  have h2 := core_right ρ Λ Γ
  linarith

/-- **Wilde Exercise 11.9.7**: the alternative relation implies the theorem when `Γ` is rank one.
The antecedent is (eq-qie:ent-unc-rewrite-1), `−H(Z|Z'AB)_ω ≥ log(1/c) − H(X|B)_σ`, which Wilde's proof
declares equivalent to (eq-ie:alt-unc-rel) `H(X|B)_σ + H(Z|E)_ω ≥ log(1/c)` through the duality
`H(Z|E)_ω = −H(Z|Z'AB)_ω` (Exercise 11.5.3, a pure `ω_{ZZ'ABE}`); the purification bookkeeping is not
formalised, so the purifying system `E` is not part of this statement and the antecedent is taken in the
`Z'AB` form. Rank one enters exactly once: `H(Z'AB)_ω = H(ZB)_τ`
(`gammaDilated_reducedRight_vonNeumannEntropy`), whence `−H(Z|Z'AB)_ω = H(Z|B)_τ − H(A|B)_ρ`. -/
theorem exercise11_9_7 (ρ : State (A ⊗ B)) (Λ Γ : POVM (Fin r) ℂ A.space)
    (hΓ : ∀ z, ∃ v : A.space, Γ.elements z = rankOne ℂ v v)
    (h : Real.log (1 / incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ))
      ≤ (measuredCQ (Measurement.ofPOVM Λ) ρ).condVonNeumannEntropy
        - (gammaDilated (Measurement.ofPOVM Γ) ρ).condVonNeumannEntropy) :
    Real.log (1 / incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ)) + ρ.condVonNeumannEntropy
      ≤ (measuredCQ (Measurement.ofPOVM Λ) ρ).condVonNeumannEntropy
        + (measuredCQ (Measurement.ofPOVM Γ) ρ).condVonNeumannEntropy := by
  have hA : Nontrivial A.space := nontrivial_left_of_state ρ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A.space)
  set ψ₀ : PureState A := pureOfNeZero v₀ hv₀
  set mΓ := Measurement.ofPOVM Γ with hmΓ
  set τ := measuredCQ mΓ ρ with hτdef
  set ω := gammaDilated mΓ ρ with hωdef
  have hV : adjoint (gammaIsometry mΓ B) ∘L gammaIsometry mΓ B = 1 :=
    adjoint_gammaIsometry_comp_self mΓ B
  have i2 := Wilde.Ch11.isScalarTower_real_complex_clm (A ⊗ B : QSystem).space
  have i3 := Wilde.Ch11.isScalarTower_real_complex_clm (qudit r ⊗ (qudit r ⊗ (A ⊗ B)) : QSystem).space
  have hτB : τ.reducedRight = ρ.reducedRight := measuredCQ_reducedRight mΓ ρ
  have h2 : ω.vonNeumannEntropy = ρ.vonNeumannEntropy := by
    rw [State.vonNeumannEntropy_def, State.vonNeumannEntropy_def, gammaDilated_op]
    exact Wilde.Ch11.vonNeumannEntropy_conj_isometry hV ρ.isDensity
  have h3 : ω.reducedRight.vonNeumannEntropy = τ.vonNeumannEntropy :=
    gammaDilated_reducedRight_vonNeumannEntropy Γ hΓ ψ₀ ρ
  have hω : ω.condVonNeumannEntropy = ρ.vonNeumannEntropy - τ.vonNeumannEntropy := by
    rw [State.condVonNeumannEntropy_def, h2, h3]
  have hτ : τ.condVonNeumannEntropy = τ.vonNeumannEntropy - ρ.reducedRight.vonNeumannEntropy := by
    rw [State.condVonNeumannEntropy_def, hτB]
  have hρ : ρ.condVonNeumannEntropy = ρ.vonNeumannEntropy - ρ.reducedRight.vonNeumannEntropy :=
    State.condVonNeumannEntropy_def ρ
  linarith [h, hω, hτ, hρ]

/-- **Wilde Theorem 11.9.5 (Uncertainty Principle with Quantum Memory)**, in the form of
`UncertaintyWithMemory` (the second POVM rank one): the core relation plus Exercise 11.9.7. -/
theorem theorem11_9_5 (A : QSystem) (r : ℕ) : UncertaintyWithMemory A r :=
  fun _B ρ Λ Γ hΓ => exercise11_9_7 ρ Λ Γ hΓ (eur_memory_core ρ Λ Γ)

/-- **Wilde Theorem 11.9.5 with its hypothesis verbatim**: at least one of the two POVMs is rank one.
The other case follows by symmetry of the conclusion and of `c` (`incompat_comm`). -/
theorem theorem11_9_5_either {A B : QSystem.{u}} (ρ : State (A ⊗ B)) (Λ Γ : POVM (Fin r) ℂ A.space)
    (h : (∀ x, ∃ v : A.space, Λ.elements x = rankOne ℂ v v)
      ∨ (∀ z, ∃ v : A.space, Γ.elements z = rankOne ℂ v v)) :
    Real.log (1 / incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM Γ)) + ρ.condVonNeumannEntropy
      ≤ (measuredCQ (Measurement.ofPOVM Λ) ρ).condVonNeumannEntropy
        + (measuredCQ (Measurement.ofPOVM Γ) ρ).condVonNeumannEntropy := by
  rcases h with hΛ | hΓ
  · have := theorem11_9_5 A r B ρ Γ Λ hΛ
    rw [incompat_comm] at this
    linarith
  · exact theorem11_9_5 A r B ρ Λ Γ hΓ

/-- Every orthonormal-basis POVM is rank one: the witness family for the theorem's hypothesis. -/
theorem isRankOne_ofOrthonormalBasis (b : OrthonormalBasis (Fin r) ℂ A.space) :
    ∀ z, ∃ v : A.space, (POVM.ofOrthonormalBasis b).elements z = rankOne ℂ v v :=
  fun z => ⟨b z, POVM.ofOrthonormalBasis_elements b z⟩

/-- The theorem for every orthonormal-basis `Γ` (the witness family, at every `A`, `B`, `ρ`, `Λ`). -/
theorem theorem11_9_5_ofOrthonormalBasis {A B : QSystem.{u}} (b : OrthonormalBasis (Fin r) ℂ A.space)
    (ρ : State (A ⊗ B))
    (Λ : POVM (Fin r) ℂ A.space) :
    Real.log (1 / incompat (Measurement.ofPOVM Λ) (Measurement.ofPOVM (POVM.ofOrthonormalBasis b)))
        + ρ.condVonNeumannEntropy
      ≤ (measuredCQ (Measurement.ofPOVM Λ) ρ).condVonNeumannEntropy
        + (measuredCQ (Measurement.ofPOVM (POVM.ofOrthonormalBasis b)) ρ).condVonNeumannEntropy :=
  theorem11_9_5_either ρ Λ _ (Or.inr (isRankOne_ofOrthonormalBasis b))

end Wilde.Ch11
