/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native coding layer: the HSW converse under additivity. For an
unrestricted `n`-use code the uniform message law and the square-root measurement of the decoder
POVM give a classical joint law; the Holevo bound (N&C Problem 12.1,
`holevoBound_of_chi_monotone`) and Fano (`Wilde.fano`) give
`log M ≤ χ(E^{⊗n}) + ε log M + log 2`; additivity and `ε → 0` then bound every achievable rate by
`χ(E)`. Literature: Holevo 1973; Wilde, QIT 2nd ed., §20.4 (converse of the HSW theorem). -/
import QITFoundation.R50.Native.Coding.HolevoBlock
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import QITFoundation.R50.Wilde.Core.Fano
import QITFoundation.R50.Wilde.Core.CondEntropy
import AxQM.Postulates.API.SquareRootMeasurement
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# HSW converse under additivity

* `bornProb_ofPOVM`: Born probabilities of the square-root measurement are `Re Tr(Λᵢ ρ)`.
* `channelHolevo_nonneg`: `0 ≤ χ(F)`.
* `log_le_of_code`: `log M ≤ χ(E^{⊗n}) + ε log M + log 2` for every code with `M ≥ 1` messages.
* `log_div_le_of_additive`: per-block rate bound under additivity.
* `classicalCapacity_le_channelHolevo_of_additive`: `C(E) ≤ χ(E)` if `χ(E^{⊗n}) ≤ n χ(E)`.
-/

open AxQM Wilde.Core.Coding Filter Topology ContinuousLinearMap

noncomputable section
namespace Native

section Measure
variable {ι : Type*} [Fintype ι] {S : QSystem}

theorem adjoint_sqrt_comp_sqrt (P : POVM ι ℂ S.space) (i : ι) :
    adjoint (cfc Real.sqrt (P.elements i)) ∘L cfc Real.sqrt (P.elements i) = P.elements i := by
  have hpos : 0 ≤ P.elements i := nonneg_iff_isPositive.mpr (P.isPositive i)
  rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ hpos,
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (P.elements i))).adjoint_eq,
    ← mul_def, CFC.sqrt_mul_sqrt_self _ hpos]

theorem bornProb_ofPOVM (P : POVM ι ℂ S.space) (ρ : State S) (i : ι) :
    (Measurement.ofPOVM P).bornProb ρ i =
      (LinearMap.trace ℂ _ ((P.elements i).comp ρ.op).toLinearMap).re := by
  unfold Measurement.bornProb POVM.toPMF
  rw [Measurement.toPOVM_elements, Measurement.ofPOVM_op, adjoint_sqrt_comp_sqrt]
  rfl

end Measure

section Nonneg
variable {T : QSystem}

theorem channelHolevo_nonneg (F : State T → State T) : 0 ≤ channelHolevo F := by
  by_cases h : Nonempty (State T)
  · obtain ⟨τ⟩ := h
    refine le_csSup_of_le (channelHolevoSet_bddAbove F)
      ⟨1, fun _ => 1, fun _ => zero_le_one, by simp, fun _ => τ, rfl⟩ ?_
    have hm : State.mix (fun _ : Fin 1 => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
        (fun _ => F τ) = F τ := by
      apply State.ext; simp
    rw [State.holevoChi_def, hm]
    simp
  · unfold channelHolevo
    have : channelHolevoSet F = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, p, hp, hs, ρ, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hs
      · exact h ⟨ρ ⟨0, hk⟩⟩
    rw [this, Real.sSup_empty]

end Nonneg

section CodeBound
variable {S : QSystem} {E : State S → State S}

theorem qaryEntropy_le (M : ℕ) (hM : 1 ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.qaryEntropy M ε ≤ ε * Real.log M + Real.log 2 := by
  unfold Real.qaryEntropy
  have hb := Real.binEntropy_le_log_two (p := ε)
  have hl : Real.log (((M : ℤ) - 1 : ℤ) : ℝ) ≤ Real.log M := by
    push_cast
    rcases eq_or_lt_of_le hM with h | h
    · subst h; simp
    · have : (0 : ℝ) < (M : ℝ) - 1 := by
        have : (1 : ℝ) < M := by exact_mod_cast h
        linarith
      exact Real.log_le_log this (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl hε]

/-- **One-shot converse bound for a code** (Holevo bound + Fano): for an `n`-use code with
`M ≥ 1` messages and average error `ε`, `log M ≤ χ(E^{⊗n}) + ε log M + log 2`. -/
theorem log_le_of_code (hE : IsChannel E) {n M : ℕ} [NeZero M] (c : ClassicalCode S n M) :
    Real.log M ≤ channelHolevo (blockChannel E hE n) + c.avgError E hE * Real.log M +
      Real.log 2 := by
  classical
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  set ρo : Fin M → State (S ^⊗ₛ n) := fun m => blockChannel E hE n (c.encoder m)
  set u : Fin M → ℝ := fun _ => (M : ℝ)⁻¹ with hu_def
  have hu : ∀ i, 0 ≤ u i := fun _ => inv_nonneg.mpr hMpos.le
  have hus : ∑ i, u i = 1 := by
    simp only [hu_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  set m := Measurement.ofPOVM c.decoder
  set p : Fin M × Fin M → ℝ := fun xy => u xy.1 * m.bornProb (ρo xy.1) xy.2 with hp_def
  have hp : ∀ q, 0 ≤ p q := fun q => mul_nonneg (hu q.1) (Measurement.bornProb_nonneg m (ρo q.1) q.2)
  have hp1 : ∑ q, p q = 1 := by
    simp only [hp_def, Fintype.sum_prod_type, ← Finset.mul_sum, Measurement.sum_bornProb_eq_one,
      mul_one, hus]
  have hI := holevoBound_of_chi_monotone u hu hus ρo m
  have hχ : State.holevoChi u hu hus ρo ≤ channelHolevo (blockChannel E hE n) :=
    le_csSup (channelHolevoSet_bddAbove _) ⟨M, u, hu, hus, c.encoder, rfl⟩
  have hfst : Real.marginalFst p = u := by
    funext x
    simp only [Real.marginalFst, hp_def, ← Finset.mul_sum, Measurement.sum_bornProb_eq_one, mul_one]
  have hHu : Real.entropy u = Real.log M := by
    simp only [Real.entropy_eq, hu_def, Real.negMulLog, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.log_inv]
    field_simp
  have hcond := Wilde.condEntropy_eq_sub p hp
  have hfano := Wilde.fano p hp hp1 id
  have herr : Wilde.errProb p id = c.avgError E hE := by
    simp only [Wilde.errProb, ClassicalCode.avgError, ClassicalCode.avgSuccess, id, hp_def, hu_def,
      ← Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bornProb_ofPOVM]
  have hdiag : ∑ y, p (id y, y) ≤ 1 := by
    rw [← hp1, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    exact Finset.single_le_sum (f := fun x => p (x, y)) (fun x _ => hp (x, y)) (Finset.mem_univ y)
  have hε0 : 0 ≤ Wilde.errProb p id := by unfold Wilde.errProb; linarith
  have hq := qaryEntropy_le M hM1 hε0
  rw [Fintype.card_fin] at hfano
  rw [Real.mutualInfo_eq, hfst, hHu] at hI
  rw [herr] at hq hε0
  have hsnd : Wilde.marginalSnd p = Real.marginalSnd p := rfl
  rw [hsnd] at hcond
  rw [hcond] at hfano
  rw [herr] at hfano
  linarith

end CodeBound

section Converse
variable {S : QSystem} {E : State S → State S}

/-- Per-block rate bound under additivity: for `n ≥ 1` and average error `ε < 1`,
`log M / n ≤ (χ(E) + log 2 / n) / (1 - ε)`. -/
theorem log_div_le_of_additive (hE : IsChannel E)
    (hadd : ∀ n : ℕ, 1 ≤ n → channelHolevo (blockChannel E hE n) ≤ n * channelHolevo E)
    {n M : ℕ} (hn : 1 ≤ n) (c : ClassicalCode S n M) (hε : c.avgError E hE < 1) :
    Real.log M / n ≤ (channelHolevo E + Real.log 2 / n) / (1 - c.avgError E hE) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1ε : 0 < 1 - c.avgError E hE := by linarith
  have hχ0 := channelHolevo_nonneg E
  have hrhs : 0 ≤ (channelHolevo E + Real.log 2 / n) / (1 - c.avgError E hE) := by
    have : 0 ≤ Real.log 2 / n := div_nonneg (Real.log_nonneg (by norm_num)) hnpos.le
    positivity
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using hrhs
  · have : NeZero M := ⟨hM.ne'⟩
    have hb := log_le_of_code hE c
    have ha := hadd n hn
    rw [div_le_div_iff₀ hnpos h1ε]
    have : (channelHolevo E + Real.log 2 / n) * n = n * channelHolevo E + Real.log 2 := by
      field_simp
    rw [this]
    nlinarith

/-- **HSW converse under additivity** (Holevo bound + Fano, Wilde §20.4): if `χ(E^{⊗n}) ≤ n χ(E)`
for every `n ≥ 1`, the operational classical capacity is at most `χ(E)`. -/
theorem classicalCapacity_le_channelHolevo_of_additive (E : State S → State S) (hE : IsChannel E)
    (hadd : ∀ n : ℕ, 1 ≤ n → channelHolevo (blockChannel E hE n) ≤ n * channelHolevo E) :
    classicalCapacity E hE ≤ channelHolevo E := by
  refine Real.sSup_le (fun R hR => ?_) (channelHolevo_nonneg E)
  obtain ⟨M, c, herr, hrate⟩ := hR
  set χ := channelHolevo E
  set f : ℕ → ℝ := fun n => (χ + Real.log 2 / n) / (1 - (c n).avgError E hE)
  have hf : Tendsto f atTop (𝓝 χ) := by
    have hnum : Tendsto (fun n : ℕ => χ + Real.log 2 / n) atTop (𝓝 (χ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun n => 1 - (c n).avgError E hE) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub herr
    have := hnum.div hden (by norm_num)
    rw [add_zero, sub_zero, div_one] at this
    exact this
  have hsmall : ∀ᶠ n in atTop, (c n).avgError E hE < 1 :=
    herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have key : ∀ δ : ℝ, 0 < δ → R - δ ≤ χ := by
    intro δ hδ
    refine ge_of_tendsto hf ?_
    filter_upwards [hrate δ hδ, hsmall, eventually_ge_atTop 1] with n h1 h2 h3
    exact h1.trans (log_div_le_of_additive hE hadd h3 (c n) h2)
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have := key ((R - χ) / 2) (by linarith)
  linarith

end Converse

end Native
