/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer: hard direction: `χ(𝒜^{⊗n}) ≤ n χ(𝒜)`, hence block additivity
`χ(𝒜^{⊗n}) = n χ(𝒜)` (KSW arXiv:1903.07747 §VI) and the converse `C(𝒜) ≤ χ(𝒜)`. The State ensemble is
moved to the matrix layer by `Native.GADC.Bridge`; the bound itself is `Mat.ensemble_nats_upper`
(closely adapted from openai/math; see NOTICE). -/
import QITFoundation.R50.Native.GADC.Bridge

open AxQM Wilde.Core Wilde.Core.Coding ContinuousLinearMap Native.GADC.Bridge

noncomputable section
namespace Native.GADC

/-- Every value of the one-shot objective on `[0,1]` is at most `χ(𝒜)`. -/
theorem objective_le_channelHolevo (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    objective γ ν p ≤ channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) := by
  rw [channelHolevo_gadc_eq_sSup_objective]
  exact le_csSup ((isCompact_Icc.image (continuous_objective γ ν)).bddAbove) ⟨p, hp, rfl⟩

/-- **Ensemble bound for the n-use GADC:** every finite ensemble on `qubit^⊗n` has
`χ ≤ n χ(𝒜)` at the output of `𝒜^{⊗n}`. -/
theorem holevoChi_block_gadc_le (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (n k : ℕ) (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ρ : Fin k → State (qubit ^⊗ₛ n)) :
    State.holevoChi p hp hs (fun i => blockChannel (gadcState γ ν hγ0 hγ1 hν0 hν1)
        (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) n (ρ i)) ≤
      (n : ℝ) * channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) := by
  rw [blockChannel_gadc_eq_krausState, State.holevoChi_def]
  have hout : ∀ i, (krausState (krausPow (kraus γ ν) n)
      (krausPow_complete _ (kraus_completeness γ ν hγ0 hγ1 hν0 hν1) n) (ρ i)).vonNeumannEntropy =
      Mat.entropy (Mat.channel γ ν n (matOf (prodBasis n) (ρ i).op)) := fun i => by
    rw [State.vonNeumannEntropy, ← matOf_krausSum]
    exact vonNeumannEntropy_eq_matOf (prodBasis n) (krausState _ _ (ρ i)).isDensity
  have hmix : (State.mix p hp hs fun i => krausState (krausPow (kraus γ ν) n)
      (krausPow_complete _ (kraus_completeness γ ν hγ0 hγ1 hν0 hν1) n) (ρ i)).vonNeumannEntropy =
      Mat.entropy (∑ i, (p i : ℂ) • Mat.channel γ ν n (matOf (prodBasis n) (ρ i).op)) := by
    rw [State.vonNeumannEntropy, vonNeumannEntropy_eq_matOf (prodBasis n) (State.mix _ _ _ _).isDensity]
    congr 1
    show matOf (prodBasis n) (∑ i, (p i : ℂ) • (krausSumₗ (krausPow (kraus γ ν) n) (ρ i).op)) = _
    rw [matOf_sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [matOf_krausSum]
  have hsum : ∑ i, p i * (krausState (krausPow (kraus γ ν) n)
      (krausPow_complete _ (kraus_completeness γ ν hγ0 hγ1 hν0 hν1) n) (ρ i)).vonNeumannEntropy =
      ∑ i, p i * Mat.entropy (Mat.channel γ ν n (matOf (prodBasis n) (ρ i).op)) :=
    Finset.sum_congr rfl fun i _ => by rw [hout]
  rw [hmix, hsum]
  exact Mat.ensemble_nats_upper γ ν ⟨hγ0, hγ1⟩ ⟨hν0, hν1⟩ p hp hs _
    (fun i => isState_matOf (prodBasis n) (ρ i).isDensity)
    (fun q hq => objective_le_channelHolevo γ ν hγ0 hγ1 hν0 hν1 hq)

/-- **Hard half:** `χ(𝒜^{⊗n}) ≤ n χ(𝒜)`. -/
theorem channelHolevo_block_gadc_le (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (n : ℕ) :
    channelHolevo (blockChannel (gadcState γ ν hγ0 hγ1 hν0 hν1)
        (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) n) ≤
      (n : ℝ) * channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) := by
  have := instNontrivialSpaceQubit
  have : Nontrivial (qubit ^⊗ₛ n).space := nontrivial_tensorPow_space n
  refine csSup_le (channelHolevoSet_nonempty _ (maximallyMixedState _)) ?_
  rintro x ⟨k, p, hp, hs, ρ, rfl⟩
  exact holevoChi_block_gadc_le γ ν hγ0 hγ1 hν0 hν1 n k p hp hs ρ

/-- **Target 1a (additivity):** `χ(𝒜^{⊗n}) = n χ(𝒜)` for every `n ≥ 1`. -/
theorem channelHolevo_gadc_block (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    channelHolevo (blockChannel (gadcState γ ν hγ0 hγ1 hν0 hν1)
        (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) n) =
      (n : ℝ) * channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) :=
  le_antisymm (channelHolevo_block_gadc_le γ ν hγ0 hγ1 hν0 hν1 n)
    (nsmul_channelHolevo_gadc_le_block γ ν hγ0 hγ1 hν0 hν1 n hn)

/-- **Target 1b (converse):** `C(𝒜) ≤ χ(𝒜)`. Proved from the generic converse and
block additivity `channelHolevo_gadc_block`. -/
theorem classicalCapacity_gadc_le (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    classicalCapacity (gadcState γ ν hγ0 hγ1 hν0 hν1) (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) ≤
      channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) :=
  classicalCapacity_le_channelHolevo_of_additive _ _ fun n hn =>
    (channelHolevo_gadc_block γ ν hγ0 hγ1 hν0 hν1 n hn).le

end Native.GADC
