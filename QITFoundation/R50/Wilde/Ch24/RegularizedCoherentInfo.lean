/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.QuantumChannel
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import AxQM.Postulates.API.TensorPowDim
import AxQM.Postulates.PiTensor
import QITFoundation.Mathlib.PiTensorProduct.InnerProduct
import QITFoundation.R50.QA.Postulates.API.TensorPowSplit
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.InfoTransport
import QITFoundation.R50.Wilde.Ch13.TensorChannelTransport
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Ch13.Theorem13_5_1
import QITFoundation.R50.Wilde.Core.Coding.ChannelTransport
import QITFoundation.R50.Wilde.Core.Coding.TensorPower
import Mathlib.Analysis.Subadditive

-- ctx7-exempt: R50 lane rule 9 forbids network use; the Mathlib names used here
-- (`Subadditive.tendsto_lim`, `Real.log_pow`, `Real.log_natCast_nonneg`) were checked by grep
-- against the pinned upstream source in `.lake/packages/mathlib`, as lane rule 6 prescribes.

/-!
# The regularised coherent information exists (Wilde §24.3, the limit in Theorem 24.3.1)

Ported from the Wilde formalization `Wilde/Ch24/RegularizedCoherentInfo.lean` (Apache-2.0); Wilde, *Quantum
Information Theory* (2nd ed.), Theorem 24.3.1, which defines
`Q_reg(N) ≡ lim_{k→∞} (1/k) Q(N^{⊗k})` and asserts the limit. This file proves it exists, from
Chapter 13's superadditivity (`Wilde.Ch13.theorem13_5_1_ge`) and Fekete's lemma
(`Subadditive.tendsto_lim`).

The transport layer (`transportMap`, `isChannel_transportMap`, the product-transport invariance of
the coherent information) lives in `Wilde/Core/Coding/ChannelTransport.lean` and
`Wilde/Ch13/InfoTransport.lean`; what stays here is stated on Chapter 13 objects.

Only the declarations the R50 packet lists are ported; the original's joint non-vacuity example at
the identity channel (Stage F) is not needed by it.
-/

namespace Wilde.Ch24

open AxQM Wilde.Core.Coding Wilde.Ch13

/-! ## Stage D — superadditivity of `Q` along the block channels -/

/-- `Q(N^{⊗m}) + Q(N^{⊗n}) ≤ Q(N^{⊗(m+n)})`: Theorem 13.5.1's superadditivity, instantiated at the
block channels `S^{⊗m}`, `S^{⊗n}` and read back through `tensorPowAdd` on both reference factors. -/
theorem channelCoherentInfo_block_superadditive {S : QSystem} {E : State S → State S}
    {hE : IsChannel E}
    (NA : ∀ k : ℕ, State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k))
    (hne : ∀ k, Nonempty (PureState ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))) (m n : ℕ) :
    Wilde.Ch13.channelCoherentInfo (NA m) + Wilde.Ch13.channelCoherentInfo (NA n)
      ≤ Wilde.Ch13.channelCoherentInfo (NA (m + n)) := by
  have := hne m
  have := hne n
  have h := Wilde.Ch13.theorem13_5_1_ge (hNA m) (hNA n) (blockSplits E hE m n)
    (isTensorChannel_id_transportMap (QSystem.tensorPowAdd S m n) (hNA (m + n)))
  rwa [channelCoherentInfo_transportMap] at h

/-! ## Stage E — Fekete: the regularised coherent information exists -/

/-- `I(A⟩B) = H(B) − H(AB) ≤ log d_B`, so `Q(N) ≤ log dim A` — the value behind
`Wilde.Ch13.channelCoherentInfoSet_bddAbove`, stated as an inequality. -/
theorem channelCoherentInfo_le_log_finrank {A : QSystem} [Nonempty (PureState (A ⊗ A))]
    (NA : State (A ⊗ A) → State (A ⊗ A)) :
    Wilde.Ch13.channelCoherentInfo NA ≤ Real.log (Module.finrank ℂ A.space : ℝ) := by
  unfold Wilde.Ch13.channelCoherentInfo
  refine csSup_le (Set.range_nonempty _) ?_
  rintro x ⟨φ, rfl⟩
  dsimp only
  rw [State.coherentInfoOfState_def]
  have h1 := State.vonNeumannEntropy_le_log_finrank (NA φ.toState).reducedRight
  have h2 := State.vonNeumannEntropy_nonneg (NA φ.toState)
  linarith

open Filter Topology in
/-- **Wilde's limit exists.** `k ↦ Q(N^{⊗k})` is superadditive (Stage D) and bounded by
`k · log dim S`, so by Fekete's lemma (`Subadditive.tendsto_lim`, applied to `−Q`) the sequence
`Q(N^{⊗k})/k` converges. -/
theorem exists_tendsto_channelCoherentInfo_div {S : QSystem} {E : State S → State S}
    {hE : IsChannel E}
    (NA : ∀ k : ℕ, State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k))
    (hne : ∀ k, Nonempty (PureState ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))) :
    ∃ L : ℝ, Tendsto (fun k : ℕ => Wilde.Ch13.channelCoherentInfo (NA k) / k) atTop (𝓝 L) := by
  set u : ℕ → ℝ := fun k => -Wilde.Ch13.channelCoherentInfo (NA k) with hu
  have hsub : Subadditive u := by
    intro m n
    have := channelCoherentInfo_block_superadditive NA hNA hne m n
    simp only [hu]
    linarith
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨-Real.log (Module.finrank ℂ S.space : ℝ), ?_⟩
    rintro x ⟨n, rfl⟩
    simp only [hu]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, div_zero]
      exact neg_nonpos.mpr (Real.log_natCast_nonneg _)
    · have := hne n
      have h := channelCoherentInfo_le_log_finrank (NA n)
      rw [QSystem.finrank_tensorPow_space, Nat.cast_pow, Real.log_pow] at h
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hn']
      linarith
  refine ⟨-hsub.lim, ?_⟩
  have := (hsub.tendsto_lim hbdd).neg
  refine this.congr fun k => ?_
  simp only [hu, neg_div, neg_neg]

end Wilde.Ch24
