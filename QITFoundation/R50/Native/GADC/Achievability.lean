/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer: achievability: `χ(𝒜) ≤ C(𝒜)` for the GADC, hence
`C(𝒜) = χ(𝒜)` (KSW arXiv:1903.07747; HSW direct part, Wilde Thm 20.3.1, specialised to the
phase-coding route). The matrix-level coding theorem `Mat.phase_rate_achievable` is closely adapted
from openai/math (see NOTICE); this file (own work) transports matrix codes to
QITFoundation's `ClassicalCode` on `qubit^⊗n`, converts OAI's bit rates to nats, and assembles the
supremum over rates. -/
import QITFoundation.R50.Native.GADC.Additivity
import QITFoundation.R50.Native.GADC.Mat.CapacityAchievability

open AxQM Wilde.Core Wilde.Core.Coding ContinuousLinearMap Native.GADC.Bridge Filter Topology
open scoped ComplexOrder

noncomputable section
set_option linter.unusedSectionVars false
namespace Native.GADC

namespace Bridge

section generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator whose matrix in the orthonormal basis `b` is `A` (inverse of `matOf b`). -/
def opOf (b : OrthonormalBasis ι ℂ E) (A : Matrix ι ι ℂ) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (Matrix.toLin b.toBasis b.toBasis A)

theorem matOf_opOf (b : OrthonormalBasis ι ℂ E) (A : Matrix ι ι ℂ) : matOf b (opOf b A) = A := by
  simp [matOf, opOf]

theorem matOf_injective (b : OrthonormalBasis ι ℂ E) : Function.Injective (matOf b) := by
  intro S T h
  have h' : (S : E →ₗ[ℂ] E) = (T : E →ₗ[ℂ] E) := (LinearMap.toMatrix b.toBasis b.toBasis).injective h
  exact ContinuousLinearMap.coe_injective h'

theorem matOf_one (b : OrthonormalBasis ι ℂ E) : matOf b (1 : E →L[ℂ] E) = 1 := by
  simp [matOf]

theorem isPositive_opOf (b : OrthonormalBasis ι ℂ E) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (opOf b A).IsPositive := by
  rw [← isPositive_toLinearMap_iff, ← LinearMap.posSemidef_toMatrix_iff b]
  have : ((opOf b A : E →L[ℂ] E) : E →ₗ[ℂ] E).toMatrix b.toBasis b.toBasis = A := matOf_opOf b A
  rwa [this]

theorem trace_eq_matOf (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) :
    LinearMap.trace ℂ E (T : E →ₗ[ℂ] E) = (matOf b T).trace := by
  rw [matOf, LinearMap.trace_eq_matrix_trace ℂ b.toBasis]

theorem isDensityOp_opOf (b : OrthonormalBasis ι ℂ E) {A : Matrix ι ι ℂ} (hA : Mat.IsState A) :
    (opOf b A).IsDensityOp :=
  ⟨isPositive_opOf b hA.1, by rw [trace_eq_matOf b, matOf_opOf]; exact hA.2⟩

end generic

/-- The state of `qubit^⊗n` whose matrix in the product basis is the density matrix `A`. -/
def stateOf {n : ℕ} (A : Mat.QMatrix n) (hA : Mat.IsState A) : State (qubit ^⊗ₛ n) where
  op := opOf (prodBasis n) A
  isDensity := isDensityOp_opOf (prodBasis n) hA

theorem matOf_stateOf {n : ℕ} (A : Mat.QMatrix n) (hA : Mat.IsState A) :
    matOf (prodBasis n) (stateOf A hA).op = A :=
  matOf_opOf _ A

end Bridge

open Bridge

/-- A matrix-level code (`Mat.Code`) as a QITFoundation `ClassicalCode` on `qubit^⊗n`. -/
def codeOf {n : ℕ} (C : Mat.Code n) : ClassicalCode qubit n C.messages where
  encoder a := stateOf (C.encoding a) (C.encoding_state a)
  decoder :=
    { elements := fun a => opOf (prodBasis n) (C.decoding a)
      isPositive := fun a => isPositive_opOf (prodBasis n) (C.decoding_pos a)
      sum_eq_one := by
        apply matOf_injective (prodBasis n)
        rw [matOf_sum, matOf_one]
        simp only [matOf_opOf]
        exact C.decoding_sum }

/-- The average error of the transported code is the matrix-level average error. -/
theorem avgError_codeOf (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {n : ℕ} (C : Mat.Code n) :
    (codeOf C).avgError (gadcState γ ν hγ0 hγ1 hν0 hν1) (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) =
      Mat.averageError γ ν C := by
  unfold ClassicalCode.avgError ClassicalCode.avgSuccess Mat.averageError
  rw [blockChannel_gadc_eq_krausState]
  congr 1
  rw [div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [trace_eq_matOf (prodBasis n), matOf_comp]
  show (matOf (prodBasis n) (opOf (prodBasis n) (C.decoding a)) *
      matOf (prodBasis n) (krausSumₗ (krausPow (kraus γ ν) n)
        (stateOf (C.encoding a) (C.encoding_state a)).op)).trace.re = _
  rw [matOf_krausSum, matOf_opOf, matOf_stateOf]

/-- OAI-style achievability (bits) of `r / log 2` gives achievability of `r` nats per use in
QITFoundation's operational sense. -/
theorem isClassicalAchievableRate_of_mat (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) {r : ℝ} (h : Mat.Achievable γ ν (r / Real.log 2)) :
    IsClassicalAchievableRate (gadcState γ ν hγ0 hγ1 hν0 hν1)
      (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) r := by
  obtain ⟨C, herr, hrate⟩ := h
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun n => (C n).messages, fun n => codeOf (C n), ?_, ?_⟩
  · simpa only [avgError_codeOf] using herr
  · intro ε hε
    filter_upwards [hrate (ε / Real.log 2) (div_pos hε hl)] with n hn
    have e1 : r / Real.log 2 - ε / Real.log 2 = (r - ε) / Real.log 2 := by ring
    have e2 : Real.log ((C n).messages : ℝ) / Real.log 2 / (n : ℝ) =
        (Real.log ((C n).messages : ℝ) / (n : ℝ)) / Real.log 2 := by ring
    rw [e1, e2] at hn
    exact (div_le_div_iff_of_pos_right hl).mp hn

/-- Every achievable rate is at most `χ(𝒜)` (per-rate form of the converse; same argument as
`classicalCapacity_le_channelHolevo_of_additive`, with block additivity). -/
theorem achievableRate_le_channelHolevo_gadc (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) {R : ℝ}
    (hR : IsClassicalAchievableRate (gadcState γ ν hγ0 hγ1 hν0 hν1)
      (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) R) :
    R ≤ channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) := by
  set E := gadcState γ ν hγ0 hγ1 hν0 hν1
  set hE := gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1
  have hadd : ∀ n : ℕ, 1 ≤ n → channelHolevo (blockChannel E hE n) ≤ n * channelHolevo E :=
    fun n hn => (channelHolevo_gadc_block γ ν hγ0 hγ1 hν0 hν1 n hn).le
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

/-- **Achievability for the GADC:** `χ(𝒜) ≤ C(𝒜)`. -/
theorem channelHolevo_gadc_le_classicalCapacity (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) ≤
      classicalCapacity (gadcState γ ν hγ0 hγ1 hν0 hν1) (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) := by
  set E := gadcState γ ν hγ0 hγ1 hν0 hν1
  set hE := gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1
  have hbdd : BddAbove {R | IsClassicalAchievableRate E hE R} :=
    ⟨channelHolevo E, fun R hR => achievableRate_le_channelHolevo_gadc γ ν hγ0 hγ1 hν0 hν1 hR⟩
  have h0 : IsClassicalAchievableRate E hE 0 :=
    isClassicalAchievableRate_of_mat γ ν hγ0 hγ1 hν0 hν1
      (by simpa only [zero_div] using Mat.zero_achievable γ ν ⟨hγ0, hγ1⟩ ⟨hν0, hν1⟩)
  have hcap0 : 0 ≤ classicalCapacity E hE := le_csSup hbdd h0
  by_contra hlt
  have hlt' : classicalCapacity E hE < channelHolevo E := not_le.mp hlt
  rw [channelHolevo_gadc_eq_sSup_objective] at hlt'
  obtain ⟨_, ⟨p, hp, rfl⟩, hcp⟩ :=
    exists_lt_of_lt_csSup ((Set.nonempty_Icc.mpr zero_le_one).image _) hlt'
  set r := (classicalCapacity E hE + objective γ ν p) / 2
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hrp : r < objective γ ν p := by simp only [r]; linarith
  have hle : r ≤ classicalCapacity E hE := le_csSup hbdd (isClassicalAchievableRate_of_mat γ ν hγ0 hγ1
    hν0 hν1 (Mat.phase_rate_achievable γ ν ⟨hγ0, hγ1⟩ ⟨hν0, hν1⟩ hp hr0 hrp))
  have : classicalCapacity E hE < r := by simp only [r]; linarith
  linarith

/-- **Target 1 (capacity theorem):** `C(𝒜_{γ,ν}) = χ(𝒜_{γ,ν})` for all `(γ,ν) ∈ [0,1]²`. Statement unchanged;
moved from `Basic.lean` (the proof needs the matrix layer, which imports `Basic`). -/
theorem classicalCapacity_gadc (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    classicalCapacity (gadcState γ ν hγ0 hγ1 hν0 hν1) (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) =
      channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) :=
  le_antisymm (classicalCapacity_gadc_le γ ν hγ0 hγ1 hν0 hν1)
    (channelHolevo_gadc_le_classicalCapacity γ ν hγ0 hγ1 hν0 hν1)

end Native.GADC
