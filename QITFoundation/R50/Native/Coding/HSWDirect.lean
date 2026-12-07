/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
HSW direct part for the native unrestricted classical capacity, proved from AxQMLib's
product-state HSW theorem. Literature: Holevo 1998, Schumacher–Westmoreland 1997; Nielsen & Chuang
Thm 12.8; Wilde, QIT 2nd ed., Thm 20.3.1. -/
import QITFoundation.R50.Native.Coding.Converse
import AxQM.NC.Ch12.Theorem12_8
import AxQM.Postulates.API.TensorPowDim


/-!
# The HSW direct part: `χ(E) ≤ C(E)`

`Native.channelHolevo_le_classicalCapacity` (statement unchanged from v0.2.0, where it was the one
open statement) is proved by two bridges to AxQMLib's product-state HSW theorem
`AxQM.channelHolevoChi_le_productStateCapacity` (Nielsen & Chuang Thm 12.8):

* (a) `channelHolevo_eq_channelHolevoChi`: foundation-ax's `channelHolevo` is AxQMLib's
  `channelHolevoChi` (same supremum over finite input ensembles of the output Holevo χ).
* (b) `isClassicalAchievableRate_of_productState`: a product-state code is an unrestricted code
  (`blockChannel_piTensor`: `E^{⊗n}` acts factorwise on product states; the decoder's inconclusive
  outcome is folded into message `0`, `foldNone`), average error ≤ maximum error, and the message
  count `⌈exp (n R)⌉₊` gives rate `≥ R`. Hence `C⁽¹⁾(E) ≤ classicalCapacity E`.

`bddAbove_classicalRates` (Holevo bound + Fano via `log_le_of_code`, with the dimension bound
`χ ≤ log d`) makes the supremum in `classicalCapacity` a genuine one. The degenerate case with no
states is handled separately (`classicalCapacity_nonneg`).
-/

open AxQM Wilde.Core.Coding Filter Topology ContinuousLinearMap

noncomputable section
namespace Native

universe u

/-- **Bridge (a).** The channel Holevo quantity of foundation-ax is AxQMLib's `channelHolevoChi`:
both are the supremum of the output Holevo χ over finite input ensembles indexed by `Fin k`. -/
theorem channelHolevo_eq_channelHolevoChi {T : QSystem.{u}} (F : State T → State T) :
    channelHolevo F = AxQM.channelHolevoChi F := by
  have h : channelHolevoSet F = AxQM.channelHolevoChiSet F := by
    ext x; exact Iff.rfl
  unfold channelHolevo AxQM.channelHolevoChi
  rw [h]

section Block
variable {S : QSystem.{u}} {E : State S → State S}

theorem sum_mapCLM_conj {κ : Type*} [Fintype κ] (n : ℕ) (A : κ → S.space →L[ℂ] S.space)
    (ρ : Fin n → (S.space →L[ℂ] S.space)) :
    ∑ k : Fin n → κ, (PiTensorProduct.mapCLM fun i => A (k i)) ∘L
        (PiTensorProduct.mapCLM fun i => ρ i) ∘L
        adjoint (PiTensorProduct.mapCLM fun i => A (k i))
      = PiTensorProduct.mapCLM fun i => ∑ a, A a ∘L ρ i ∘L adjoint (A a) := by
  have h1 : ∀ k : Fin n → κ, (PiTensorProduct.mapCLM fun i => A (k i)) ∘L
        (PiTensorProduct.mapCLM fun i => ρ i) ∘L adjoint (PiTensorProduct.mapCLM fun i => A (k i))
      = PiTensorProduct.mapCLM (fun i => A (k i) ∘L ρ i ∘L adjoint (A (k i))) := by
    intro k
    rw [PiTensorProduct.mapCLM_adjoint, ← PiTensorProduct.mapCLM_comp,
      ← PiTensorProduct.mapCLM_comp]
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  exact mapCLM_sum_pi (fun (i : Fin n) (a : κ) => A a ∘L ρ i ∘L adjoint (A a))

/-- **`E^{⊗n}` acts factorwise on product states.** -/
theorem blockChannel_piTensor (hE : IsChannel E) (n : ℕ) (ρ : Fin n → State S) :
    blockChannel E hE n (State.piTensor ρ) = State.piTensor (fun i => E (ρ i)) := by
  classical
  apply State.ext
  have hK := (Classical.choose_spec (exists_kraus_of_isChannel hE)).2
  set A := Classical.choose (exists_kraus_of_isChannel hE)
  have h2 : (PiTensorProduct.mapCLM fun i => (E (ρ i)).op) =
      PiTensorProduct.mapCLM fun i => ∑ a, A a ∘L (ρ i).op ∘L adjoint (A a) := by
    congr 1; funext i; rw [hK]; rfl
  exact (sum_mapCLM_conj n A (fun i => (ρ i).op)).trans h2.symm

section Inclusion
variable {X : QSystem.{u}} {K : ℕ}

/-- Fold the inconclusive outcome `none` of a decoding measurement into message `0`, giving a POVM
on `Fin K` (success probabilities can only increase). -/
def foldNone {K : ℕ} (hK : 0 < K) (m : Measurement (Option (Fin K)) X) : POVM (Fin K) ℂ X.space where
  elements i := m.toPOVM.elements (some i) + if i = ⟨0, hK⟩ then m.toPOVM.elements none else 0
  isPositive i := by
    refine (m.toPOVM.isPositive (some i)).add ?_
    split_ifs
    · exact m.toPOVM.isPositive none
    · exact ContinuousLinearMap.isPositive_zero
  sum_eq_one := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨0, hK⟩ : Fin K)
      (fun _ => m.toPOVM.elements none)]
    simp only [Finset.mem_univ, ite_true]
    have := m.toPOVM.sum_eq_one
    rw [Fintype.sum_option] at this
    rw [← this]; abel

theorem bornProb_eq_re_trace (m : Measurement (Option (Fin K)) X) (ρ : State X) (i : Option (Fin K)) :
    m.bornProb ρ i = (LinearMap.trace ℂ _ ((m.toPOVM.elements i).comp ρ.op).toLinearMap).re := by
  unfold Measurement.bornProb POVM.toPMF
  rfl


/-- A product-state code, read as an unrestricted code: encode by the product state, decode with the
inconclusive outcome folded into message `0`. -/
def toClassicalCode {n : ℕ} (c : AxQM.ProductStateCode E n K) (hK : 0 < K) :
    ClassicalCode S n K where
  encoder m := State.piTensor (c.encoder m)
  decoder := foldNone hK c.decoder

end Inclusion

section Inclusion2
variable {S : QSystem.{u}} {E : State S → State S} {n K : ℕ}

theorem ClassicalCode.avgSuccess_le_one (hE : IsChannel E) (c : ClassicalCode S n K) :
    c.avgSuccess E hE ≤ 1 := by
  unfold ClassicalCode.avgSuccess
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have : ∀ m, (LinearMap.trace ℂ _
      ((c.decoder.elements m).comp (blockChannel E hE n (c.encoder m)).op).toLinearMap).re ≤ 1 := by
    intro m
    rw [← bornProb_ofPOVM]
    exact Measurement.bornProb_le_one _ _ _
  calc (K : ℝ)⁻¹ * _ ≤ (K : ℝ)⁻¹ * ∑ _m : Fin K, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => this m) (inv_nonneg.mpr hKr.le)
    _ = 1 := by simp; field_simp

theorem ClassicalCode.avgError_nonneg (hE : IsChannel E) (c : ClassicalCode S n K) :
    0 ≤ c.avgError E hE := by
  unfold ClassicalCode.avgError; linarith [c.avgSuccess_le_one hE]

theorem avgError_toClassical_le (hE : IsChannel E) (c : AxQM.ProductStateCode E n K) (hK : 0 < K) :
    (toClassicalCode c hK).avgError E hE ≤ c.avgError := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hterm : ∀ m : Fin K, c.successProb m ≤ (LinearMap.trace ℂ _
      (((toClassicalCode c hK).decoder.elements m).comp
        (blockChannel E hE n ((toClassicalCode c hK).encoder m)).op).toLinearMap).re := by
    intro m
    have hb : blockChannel E hE n ((toClassicalCode c hK).encoder m) = c.outputCodeword m :=
      blockChannel_piTensor hE n (c.encoder m)
    rw [hb]
    show c.decoder.bornProb (c.outputCodeword m) (some m) ≤ _
    simp only [toClassicalCode, foldNone, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.toLinearMap_add, map_add, Complex.add_re]
    rw [bornProb_eq_re_trace c.decoder _ (some m)]
    have h0 : 0 ≤ (LinearMap.trace ℂ _ (((if m = (⟨0, hK⟩ : Fin K) then c.decoder.toPOVM.elements none
        else 0 : (S ^⊗ₛ n).space →L[ℂ] (S ^⊗ₛ n).space)).comp (c.outputCodeword m).op).toLinearMap).re := by
      split_ifs
      · rw [← bornProb_eq_re_trace]; exact Measurement.bornProb_nonneg _ _ _
      · have h : ((0 : (S ^⊗ₛ n).space →L[ℂ] (S ^⊗ₛ n).space).comp (c.outputCodeword m).op) = 0 :=
          ContinuousLinearMap.zero_comp _
        erw [h, ContinuousLinearMap.toLinearMap_zero, map_zero]; simp
    linarith
  have hsum := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => hterm m)
  unfold ClassicalCode.avgError ClassicalCode.avgSuccess AxQM.ProductStateCode.avgError
  simp only [AxQM.ProductStateCode.errorProb, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [sub_div, div_self hKr.ne', div_eq_inv_mul]
  have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKr.le)
  linarith


theorem ClassicalCode.avgError_of_eq_zero (hE : IsChannel E) (c : ClassicalCode S n K) (h : K = 0) :
    c.avgError E hE = 1 := by
  subst h
  simp [ClassicalCode.avgError, ClassicalCode.avgSuccess]

/-- Every rate achievable by a product-state code is achievable by an unrestricted code. -/
theorem isClassicalAchievableRate_of_productState (hE : IsChannel E) {R : ℝ}
    (h : AxQM.IsProductStateAchievableRate E R) : IsClassicalAchievableRate E hE R := by
  obtain ⟨code, hcode⟩ := h
  have hK : ∀ n : ℕ, 0 < ⌈Real.exp ((n : ℝ) * R)⌉₊ := fun n => Nat.ceil_pos.mpr (Real.exp_pos _)
  refine ⟨fun n => ⌈Real.exp ((n : ℝ) * R)⌉₊, fun n => toClassicalCode (code n) (hK n), ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcode
      (fun n => ClassicalCode.avgError_nonneg hE _)
      (fun n => (avgError_toClassical_le hE (code n) (hK n)).trans (code n).avgError_le_maxError)
  · intro ε hε
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ) * R ≤ Real.log ⌈Real.exp ((n : ℝ) * R)⌉₊ :=
      calc (n : ℝ) * R = Real.log (Real.exp ((n : ℝ) * R)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
    rw [le_div_iff₀ hnpos]
    nlinarith

theorem channelHolevo_le_log_finrank {T : QSystem.{u}} (F : State T → State T) :
    channelHolevo F ≤ Real.log (Module.finrank ℂ T.space : ℝ) := by
  refine Real.sSup_le (fun x hx => ?_) (Real.log_natCast_nonneg _)
  obtain ⟨k, p, hp, hs, ρ, rfl⟩ := hx
  rw [State.holevoChi_def]
  have h1 := State.vonNeumannEntropy_le_log_finrank (State.mix p hp hs fun i => F (ρ i))
  have h2 : 0 ≤ ∑ i, p i * (F (ρ i)).vonNeumannEntropy :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (State.vonNeumannEntropy_nonneg _)
  linarith

/-- The achievable-rate set of unrestricted codes is bounded above (by `2 log d + 2 log 2 + 1`). -/
theorem bddAbove_classicalRates (hE : IsChannel E) :
    BddAbove {R | IsClassicalAchievableRate E hE R} := by
  set d : ℝ := (Module.finrank ℂ S.space : ℝ)
  have hd : 0 ≤ Real.log d := Real.log_natCast_nonneg _
  refine ⟨2 * Real.log d + 2 * Real.log 2 + 1, ?_⟩
  rintro R ⟨M, c, herr, hrate⟩
  have hsmall : ∀ᶠ n in atTop, (c n).avgError E hE < 1 / 2 :=
    herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev := ((hrate 1 one_pos).and hsmall).and (eventually_ge_atTop 1)
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := hev.exists
  have hnpos : (0 : ℝ) < n := by exact_mod_cast h3
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hblock : Real.log (M n : ℝ) ≤ 2 * (n * Real.log d + Real.log 2) := by
    rcases Nat.eq_zero_or_pos (M n) with h0 | h0
    · rw [h0]; simp; positivity
    · have : NeZero (M n) := ⟨h0.ne'⟩
      have hb := log_le_of_code hE (c n)
      have hχ := channelHolevo_le_log_finrank (blockChannel E hE n)
      have hdim : Real.log (Module.finrank ℂ (S ^⊗ₛ n).space : ℝ) = n * Real.log d := by
        rw [QSystem.finrank_tensorPow_space, Nat.cast_pow, Real.log_pow]
      have hlm : 0 ≤ Real.log (M n : ℝ) := Real.log_natCast_nonneg _
      have := mul_le_mul_of_nonneg_right h2.le hlm
      nlinarith
  have hrate' : R - 1 ≤ Real.log (M n : ℝ) / n := h1
  rw [le_div_iff₀ hnpos] at hrate'
  have h4 : Real.log 2 ≤ n * Real.log 2 := by nlinarith [(show (1 : ℝ) ≤ n by exact_mod_cast h3)]
  nlinarith

theorem classicalCapacity_nonneg (hE : IsChannel E) : 0 ≤ classicalCapacity E hE := by
  unfold classicalCapacity
  rcases Set.eq_empty_or_nonempty {R | IsClassicalAchievableRate E hE R} with h | ⟨R, M, c, herr, hrate⟩
  · rw [h, Real.sSup_empty]
  · refine le_csSup (bddAbove_classicalRates hE) ?_
    refine ⟨M, c, herr, fun ε hε => ?_⟩
    have hsmall : ∀ᶠ n in atTop, (c n).avgError E hE < 1 :=
      herr.eventually (gt_mem_nhds one_pos)
    filter_upwards [hsmall] with n hn
    have hM : M n ≠ 0 := fun h0 => by
      have := ClassicalCode.avgError_of_eq_zero hE (c n) h0
      linarith
    have : 0 ≤ Real.log (M n : ℝ) / n := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    linarith

/-- **HSW direct part** (Wilde Thm 20.3.1, `≥`): the one-shot Holevo information is achievable.
Proved from AxQMLib's product-state HSW theorem (`AxQM.channelHolevoChi_le_productStateCapacity`)
by the bridges `channelHolevo_eq_channelHolevoChi` (a) and
`isClassicalAchievableRate_of_productState` (b: every product-state code is an unrestricted code). -/
theorem channelHolevo_le_classicalCapacity (E : State S → State S) (hE : IsChannel E) :
    channelHolevo E ≤ classicalCapacity E hE := by
  by_cases hne : Nonempty (State S)
  · have hP : AxQM.productStateCapacity E ≤ classicalCapacity E hE :=
      csSup_le_csSup (bddAbove_classicalRates hE) ⟨0, AxQM.isProductStateAchievableRate_zero E⟩
        (fun R hR => isClassicalAchievableRate_of_productState hE hR)
    rw [channelHolevo_eq_channelHolevoChi]
    exact (AxQM.channelHolevoChi_le_productStateCapacity E).trans hP
  · have h0 : channelHolevoSet E = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨k, p, hp, hs, ρ, rfl⟩ := hx
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hs
      · exact hne ⟨ρ ⟨0, hk⟩⟩
    have : channelHolevo E = 0 := by unfold channelHolevo; rw [h0, Real.sSup_empty]
    rw [this]
    exact classicalCapacity_nonneg hE

end Inclusion2
end Block
end Native
