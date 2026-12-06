/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Core.ChannelHolevoChi
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.QuantumChannel
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import AxQM.Core.ChannelHolevoChiPure
import AxQM.Postulates.API.Ensemble
import QITFoundation.Mathlib.Eigenbasis
import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
import AxQM.NC.Ch11.Theorem11_15
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.NC.Ch12.CoherentInformation
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import QITFoundation.R50.QA.Postulates.API.EntropyComposite
import AxQM.Postulates.API.Fidelity
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.QA.Postulates.StateSpace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import AxQM.Postulates.API.FidelityPure
import Mathlib.Analysis.InnerProductSpace.Trace
import AxQM.Postulates.API.MaximallyMixed
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.QA.Postulates.Evolution
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace
import AxQM.Postulates.API.ReducedStateComm
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.Postulates.API.SystemIsoCongrTmul
import QITFoundation.R50.Wilde.Ch09.Definition9_5_1
import QITFoundation.R50.Wilde.Ch09.Exercise9_5_1
import QITFoundation.R50.Wilde.Ch09.Exercise9_5_2
import QITFoundation.R50.Wilde.Ch09.Theorem9_3_1
import QITFoundation.R50.Wilde.Ch11.Exercise11_10_1
import QITFoundation.R50.Wilde.Ch11.Theorem11_10_3
import QITFoundation.R50.Wilde.Ch11.Theorem11_10_4
import QITFoundation.R50.Wilde.Ch11.Theorem11_10_5
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.Exercise13_5_1
import QITFoundation.R50.Wilde.Ch13.Property13_5_1
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Ch24.RegularizedCoherentInfo
import QITFoundation.R50.Wilde.Core.ChannelDilationUnitary
import QITFoundation.R50.Wilde.Core.ChannelOnLeftConditioner
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.Coding.ChannelOnLeft
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.Coding.Code
import QITFoundation.R50.Wilde.Core.Coding.KrausPowOperator
import QITFoundation.R50.Wilde.Core.Coding.QuantumCapacity
import QITFoundation.R50.Wilde.Core.Coding.QuantumCode
import QITFoundation.R50.Wilde.Core.Coding.QuantumFidelity
import QITFoundation.R50.Wilde.Core.Coding.TensorPower
import QITFoundation.R50.Wilde.Core.CoherentInfoChannelBetween
import QITFoundation.R50.Wilde.Core.CondEntropyChannelBetween
import QITFoundation.R50.Wilde.Core.DilatedPureCoherentInfo
import QITFoundation.R50.Wilde.Core.TensorChannelDilation
import QITFoundation.R50.Wilde.Core.TensorChannelOf
import QITFoundation.R50.Wilde.Core.TensorChannelOfMarginal

-- ctx7-exempt: R50 lane rule 9 forbids network use; the Mathlib names used here
-- (`Real.sSup_le`, `le_of_tendsto_of_tendsto`, `tendsto_inv_atTop_nhds_zero_nat`,
-- `finrank_euclideanSpace_fin`) were checked by grep against the pinned upstream source in
-- `.lake/packages/mathlib`, as lane rule 6 prescribes.

/-!
# Wilde Theorem 24.3.1, the converse half: `C_Q(N) ≤ Q_reg(N)` (§24.5)

Ported from the Wilde formalization `Wilde/Ch24/Theorem24_3_1.lean` (Apache-2.0); Wilde, *Quantum Information
Theory* (2nd ed.), Chapter 24, §24.5 — the CONVERSE half of the quantum capacity theorem.

The route: the code's entanglement fidelity is Wilde's `F_e` of the overall map
(`entFidelity_eq_entanglementFidelity`); the fidelity criterion bounds the trace distance between
the maximally entangled input and the decoded output (`traceDistance_channelOnConditioner_overall_le`,
Wilde Theorem 9.3.1); Alicki–Fannes–Winter (Wilde Exercise 11.10.1) turns that into a coherent
information bound; data processing removes the decoder and the encoder's reference extension is
bounded by `Q(N^{⊗m})` (`coherentInfoOfState_channelOnConditioner_overall_le`). Dividing by `m` and
passing to the limit gives `theorem24_3_1_le`.

Only the declarations the R50 packet lists are ported (plus the one helper they need); the source's
`theorem24_3_1_book` `Prop` is not needed by them. The DIRECT half (`≥`) is not proved here and is
not claimed.
-/

namespace Wilde.Ch24

open AxQM Filter Topology Wilde.Core Wilde.Core.Coding

/-- **Bridge 1: the code's entanglement fidelity is Wilde's `F_e` of the overall map.** -/
theorem entFidelity_eq_entanglementFidelity {S : QSystem} {E : State S → State S} {hE : IsChannel E}
    {n : ℕ} {Q : QSystem} [Nontrivial Q.space] (c : QuantumCode E hE n Q) (ρ : State Q) :
    QuantumCode.entFidelity c ρ
      = Wilde.Ch09.entanglementFidelity c.overall
          (isChannelTo_of_isChannel c.isChannel_overall) ρ := by
  classical
  have hK : ∀ σ : State Q, (c.overall σ).op
      = ContinuousLinearMap.krausSumₗ
          (Classical.choose (exists_kraus_of_isChannel c.isChannel_overall)) σ.op :=
    (Classical.choose_spec (exists_kraus_of_isChannel c.isChannel_overall)).2
  rw [Wilde.Ch09.entanglementFidelity,
    Wilde.Ch09.entanglementFidelityAt_eq_sum_normSq_trace_of_kraus c.overall
      (isChannelTo_of_isChannel c.isChannel_overall)
      (Classical.choose (exists_kraus_of_isChannel c.isChannel_overall)) hK ρ.purify,
    ρ.purify_reducedLeft_eq]
  rfl

variable {S : QSystem.{0}}

/-- **Ampliation is functorial**: `(id ⊗ (g ∘ f)) = (id ⊗ g) ∘ (id ⊗ f)`. -/
theorem channelOnConditioner_comp {R A B C : QSystem.{0}}
    (f : State A → State B) (hf : IsChannelTo f) (g : State B → State C) (hg : IsChannelTo g)
    (hgf : IsChannelTo (fun ρ => g (f ρ))) (σ : State (R ⊗ A)) :
    channelOnConditioner (A := R) (fun ρ => g (f ρ)) hgf σ
      = channelOnConditioner (A := R) g hg (channelOnConditioner (A := R) f hf σ) := by
  have hh : IsChannelTo (fun σ : State (R ⊗ A) =>
      channelOnConditioner (A := R) g hg (channelOnConditioner (A := R) f hf σ)) :=
    IsChannelTo.comp
      (isChannelTo_tensorChannelOf _ (isChannelTo_of_isChannel isChannel_id) f hf)
      (isChannelTo_tensorChannelOf _ (isChannelTo_of_isChannel isChannel_id) g hg)
  have hprod : ∀ (ρ : State R) (τ : State A),
      channelOnConditioner (A := R) g hg (channelOnConditioner (A := R) f hf (ρ.tmul τ))
        = ((id : State R → State R) ρ).tmul (g (f τ)) := by
    intro ρ τ
    have h1 : channelOnConditioner (A := R) f hf (ρ.tmul τ) = ρ.tmul (f τ) := by
      rw [channelOnConditioner, tensorChannelOf_tmul]; rfl
    rw [h1, channelOnConditioner, tensorChannelOf_tmul]
  exact (eq_tensorChannelOf_of_forall_tmul (isChannelTo_of_isChannel isChannel_id) hgf hh
    hprod σ).symm

/-- **Every reference-extended input is bounded by `Q(N)`** — Wilde's Exercise 13.5.1 `≤` half at an
ARBITRARY reference system and an ARBITRARY (possibly mixed) input.

`Wilde.Ch13.exercise13_5_1_le` bounds the supremum over the corpus' `I_c(ρ, N)`, which is the value
at a purification on the COPY reference `B ⊗ B`. The converse of §24.5 feeds the channel a state on
`R ⊗ B` with `R` the protected system's reference and the `R`-marginal mixed, so neither restriction
survives. Both are removed here and neither costs new mathematics: the reference generality is
`Wilde.Core.coherentInfoOfState_dilatedChannelOnRight_pure`, and the mixedness is the concavity of
the conditional entropy (`State.condVonNeumannEntropy_concave`) applied to the eigenensemble
(`Ensemble.ofState`), a channel being affine over mixtures (`map_mix_of_isChannel`). -/
theorem coherentInfoOfState_channelOnConditioner_le_channelCoherentInfo
    {R B : QSystem.{0}} {N : State B → State B} (hN : IsChannel N)
    {NA : State (B ⊗ B) → State (B ⊗ B)} (hNA : Wilde.Ch13.IsTensorChannel id N NA)
    [Nonempty (State B)] (chi : State (R ⊗ B)) :
    (channelOnConditioner N (isChannelTo_of_isChannel hN) chi).coherentInfoOfState
      ≤ Wilde.Ch13.channelCoherentInfo NA := by
  classical
  have hch : IsChannel (channelOnConditioner (A := R) N (isChannelTo_of_isChannel hN)) :=
    isChannel_of_isChannelTo (isChannelTo_tensorChannelOf _
      (isChannelTo_of_isChannel isChannel_id) _ (isChannelTo_of_isChannel hN))
  obtain ⟨Cenv, U, om, hU⟩ := Wilde.Core.exists_dilatedChannel hN
  have hprodR : ∀ (rho : State R) (t : State B),
      channelOnConditioner (A := R) N (isChannelTo_of_isChannel hN) (rho.tmul t)
        = rho.tmul (N t) := by
    intro rho t
    rw [channelOnConditioner, tensorChannelOf_tmul]
    rfl
  have hdilR : ∀ s : State (R ⊗ B),
      channelOnConditioner (A := R) N (isChannelTo_of_isChannel hN) s
        = s.dilatedChannelOnRight U om :=
    fun s => Wilde.Core.eq_dilatedChannelOnRight_of_forall_tmul hch hprodR U om hU s
  have hdilNA : ∀ s : State (B ⊗ B), NA s = s.dilatedChannelOnRight U om :=
    fun s => Wilde.Core.eq_dilatedChannelOnRight_of_forall_tmul hNA.1 hNA.2 U om hU s
  have hpure : ∀ psi : PureState (R ⊗ B),
      (channelOnConditioner (A := R) N (isChannelTo_of_isChannel hN)
        psi.toState).coherentInfoOfState ≤ Wilde.Ch13.channelCoherentInfo NA := by
    intro psi
    rw [hdilR, Wilde.Core.coherentInfoOfState_dilatedChannelOnRight_pure]
    exact le_trans (le_csSup (Wilde.Ch13.coherentInfoRange_bddAbove U om) ⟨_, rfl⟩)
      (Wilde.Ch13.exercise13_5_1_le U om hdilNA)
  set en := Ensemble.ofState chi with hen
  have hmix : chi = State.mix en.prob en.prob_nonneg en.sum_prob
      (fun i => (en.states i).toState) := by
    rw [hen, ← Ensemble.toState_eq_mix, Ensemble.ofState_toState]
  rw [hmix, AxQM.map_mix_of_isChannel hch]
  have hconc := State.condVonNeumannEntropy_concave en.prob en.prob_nonneg en.sum_prob
    (fun i => channelOnConditioner (A := R) N (isChannelTo_of_isChannel hN) (en.states i).toState)
  have hterm : ∑ i, en.prob i *
      -(channelOnConditioner (A := R) N (isChannelTo_of_isChannel hN)
        (en.states i).toState).condVonNeumannEntropy
      ≤ Wilde.Ch13.channelCoherentInfo NA := by
    have hsum : ∑ _i : Fin en.card, en.prob _i * Wilde.Ch13.channelCoherentInfo NA
        = Wilde.Ch13.channelCoherentInfo NA := by
      rw [← Finset.sum_mul, en.sum_prob, one_mul]
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (en.prob_nonneg i)
    have := hpure (en.states i)
    rwa [State.coherentInfoOfState] at this
  have hneg : ∑ i, en.prob i *
      -(channelOnConditioner (A := R) N (isChannelTo_of_isChannel hN)
        (en.states i).toState).condVonNeumannEntropy
      = -∑ i, en.prob i *
        (channelOnConditioner (A := R) N (isChannelTo_of_isChannel hN)
          (en.states i).toState).condVonNeumannEntropy := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [State.coherentInfoOfState]
  rw [hneg] at hterm
  linarith

/-- **The converse's data-processing chain.** For ANY reference `R` and any input on `R ⊗ Q`, the
coherent information surviving the code's encode–transmit–decode map is at most `Q(N^{⊗m})`.

Encode, block channel and decode are split by `channelOnConditioner_comp`; the decoder is removed by
`Wilde.Core.coherentInfoOfState_channelOnConditioner_le` (the between-systems data-processing
inequality — the decoder goes `S^{⊗m} → Q`); what is left is a reference-extended input to the block
channel, bounded by `coherentInfoOfState_channelOnConditioner_le_channelCoherentInfo`. -/
theorem coherentInfoOfState_channelOnConditioner_overall_le {E : State S → State S}
    {hE : IsChannel E} (m : ℕ) {Q : QSystem.{0}} (c : QuantumCode E hE m Q)
    {NAm : State ((S ^⊗ₛ m) ⊗ (S ^⊗ₛ m)) → State ((S ^⊗ₛ m) ⊗ (S ^⊗ₛ m))}
    (hNAm : Wilde.Ch13.IsTensorChannel id (blockChannel E hE m) NAm)
    [Nonempty (State (S ^⊗ₛ m))] {R : QSystem.{0}} (chi : State (R ⊗ Q)) :
    (channelOnConditioner c.overall (isChannelTo_of_isChannel c.isChannel_overall)
      chi).coherentInfoOfState ≤ Wilde.Ch13.channelCoherentInfo NAm := by
  unfold QuantumCode.overall
  have hmid : IsChannelTo (fun rho : State Q => blockChannel E hE m (c.encoder rho)) :=
    IsChannelTo.comp c.encoderChannel (isChannelTo_of_isChannel (isChannel_blockChannel hE m))
  have hsplit : channelOnConditioner
      (fun rho : State Q => c.decoder (blockChannel E hE m (c.encoder rho)))
      (isChannelTo_of_isChannel c.isChannel_overall) chi
      = channelOnConditioner c.decoder c.decoderChannel
        (channelOnConditioner (fun rho : State Q => blockChannel E hE m (c.encoder rho))
          hmid chi) :=
    channelOnConditioner_comp (R := R) (A := Q) (B := S ^⊗ₛ m) (C := Q)
      (fun rho : State Q => blockChannel E hE m (c.encoder rho)) hmid c.decoder c.decoderChannel
      (isChannelTo_of_isChannel c.isChannel_overall) chi
  have hsplit2 : channelOnConditioner (fun rho : State Q => blockChannel E hE m (c.encoder rho))
      hmid chi
      = channelOnConditioner (blockChannel E hE m)
        (isChannelTo_of_isChannel (isChannel_blockChannel hE m))
        (channelOnConditioner c.encoder c.encoderChannel chi) :=
    channelOnConditioner_comp (R := R) (A := Q) (B := S ^⊗ₛ m) (C := S ^⊗ₛ m)
      c.encoder c.encoderChannel (blockChannel E hE m)
      (isChannelTo_of_isChannel (isChannel_blockChannel hE m)) hmid chi
  rw [hsplit, hsplit2]
  refine le_trans (Wilde.Core.coherentInfoOfState_channelOnConditioner_le c.decoder
    c.decoderChannel _) ?_
  exact coherentInfoOfState_channelOnConditioner_le_channelCoherentInfo
    (isChannel_blockChannel hE m) hNAm _

/-- **The fidelity criterion as a trace distance, in the coherent-information orientation.**

`F_e ≥ 1 − δ` bounds the trace distance between the maximally entangled input and the decoded
output by `√(1 − F_e)`, after the one swap that moves the reference from the right factor (where the
entanglement fidelity puts it) to the left (where the coherent information reads it). -/
theorem traceDistance_channelOnConditioner_overall_le {E : State S → State S} {hE : IsChannel E}
    (m : ℕ) {Q : QSystem.{0}} (hQ : Nontrivial Q.space) (c : QuantumCode E hE m Q) :
    (((maximallyMixedState Q).purify.toState.congr
        (QSystem.Iso.comm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim)))))).traceDistance
      (channelOnConditioner c.overall (isChannelTo_of_isChannel c.isChannel_overall)
        ((maximallyMixedState Q).purify.toState.congr
          (QSystem.Iso.comm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim))))))
      ≤ Real.sqrt (1 - QuantumCode.fidelityMaxMix c hQ) := by
  have := hQ
  have hover : IsChannelTo c.overall := isChannelTo_of_isChannel c.isChannel_overall
  have hFsq : ((maximallyMixedState Q).purify.toState.fidelity
      (channelOnLeft c.overall hover (maximallyMixedState Q).purify.toState)) ^ 2
      = QuantumCode.fidelityMaxMix c hQ := by
    rw [State.fidelity_toState_sq, QuantumCode.fidelityMaxMix,
      entFidelity_eq_entanglementFidelity,
      Wilde.Ch09.entanglementFidelity_eq_at c.overall hover _ (maximallyMixedState Q).purify
        (State.purify_reducedLeft_eq _)]
    rfl
  have htd : (maximallyMixedState Q).purify.toState.traceDistance
      (channelOnLeft c.overall hover (maximallyMixedState Q).purify.toState)
      ≤ Real.sqrt (1 - QuantumCode.fidelityMaxMix c hQ) := by
    have h := (Wilde.Ch09.one_sub_fidelity_le_traceDistance_le_sqrt_of_state
      (maximallyMixedState Q).purify.toState
      (channelOnLeft c.overall hover (maximallyMixedState Q).purify.toState)).2
    rwa [hFsq] at h
  have hswap : channelOnConditioner c.overall hover
      ((maximallyMixedState Q).purify.toState.congr
        (QSystem.Iso.comm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim)))))
      = (channelOnLeft c.overall hover (maximallyMixedState Q).purify.toState).congr
        (QSystem.Iso.comm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim)))) := by
    rw [Wilde.Core.channelOnConditioner_eq_congr_channelOnLeft
        (A := QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim))) (B := Q) (C := Q),
      ← QSystem.Iso.comm_symm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim))),
      State.congr_symm_congr]
  rw [hswap, Wilde.Ch11.traceDistance_congr]
  exact htd

/-- **The one-block converse bound** (Wilde tex:858). For a code of block length `m` protecting `Q`,

`(1 − 2ε) log d_Q ≤ Q(N^{⊗m}) + g₂(ε)`,  `ε := √(1 − F_e)`,

with `F_e` the code's entanglement fidelity at the maximally mixed state — the criterion
`IsQuantumAchievableRate` scores. The maximally entangled input has coherent information `log d_Q`;
Alicki–Fannes–Winter (`Wilde.Ch11.abs_coherentInfo_sub_le_of_traceDistance_le`) bounds the change
under the trace distance the fidelity criterion supplies; and the decoded value is bounded by
`Q(N^{⊗m})`. -/
theorem converse_block_bound {E : State S → State S} {hE : IsChannel E} (m : ℕ)
    {Q : QSystem.{0}} (hQ : Nontrivial Q.space) (c : QuantumCode E hE m Q)
    {NAm : State ((S ^⊗ₛ m) ⊗ (S ^⊗ₛ m)) → State ((S ^⊗ₛ m) ⊗ (S ^⊗ₛ m))}
    (hNAm : Wilde.Ch13.IsTensorChannel id (blockChannel E hE m) NAm)
    [Nonempty (State (S ^⊗ₛ m))] :
    (1 - 2 * Real.sqrt (1 - QuantumCode.fidelityMaxMix c hQ)) * Real.log (Q.dim)
      ≤ Wilde.Ch13.channelCoherentInfo NAm
        + Wilde.Ch11.g2 (Real.sqrt (1 - QuantumCode.fidelityMaxMix c hQ)) := by
  have := hQ
  have hF0 : 0 ≤ QuantumCode.fidelityMaxMix c hQ := QuantumCode.entFidelity_nonneg c _
  have heps0 : 0 ≤ Real.sqrt (1 - QuantumCode.fidelityMaxMix c hQ) := Real.sqrt_nonneg _
  have heps1 : Real.sqrt (1 - QuantumCode.fidelityMaxMix c hQ) ≤ 1 := by
    calc Real.sqrt (1 - QuantumCode.fidelityMaxMix c hQ) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hPsici : ((maximallyMixedState Q).purify.toState.congr
      (QSystem.Iso.comm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim))))).coherentInfoOfState
      = Real.log (Q.dim) := by
    rw [State.coherentInfoOfState_def, ← State.reducedLeft_congr_comm,
      State.vonNeumannEntropy_congr, PureState.vonNeumannEntropy_toState_eq_zero,
      State.purify_reducedLeft_eq, State.vonNeumannEntropy_maximallyMixed, QSystem.dim, sub_zero]
  have hrefdim : (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim))).dim = Q.dim :=
    finrank_euclideanSpace_fin
  have hAFW := Wilde.Ch11.abs_coherentInfo_sub_le_of_traceDistance_le
    ((maximallyMixedState Q).purify.toState.congr
      (QSystem.Iso.comm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim)))))
    (channelOnConditioner c.overall (isChannelTo_of_isChannel c.isChannel_overall)
      ((maximallyMixedState Q).purify.toState.congr
        (QSystem.Iso.comm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim))))))
    ⟨heps0, heps1⟩ (traceDistance_channelOnConditioner_overall_le m hQ c)
  rw [hrefdim, hPsici] at hAFW
  have hQb := coherentInfoOfState_channelOnConditioner_overall_le m c hNAm
    ((maximallyMixedState Q).purify.toState.congr
      (QSystem.Iso.comm Q (QSystem.ofModel (EuclideanSpace ℂ (Fin Q.dim)))))
  have habs := abs_le.mp hAFW
  linarith [habs.1, habs.2, hQb]

namespace R50Aux

/-- A nontrivial system has a pure state: normalise any nonzero vector. Local to this file; it only
discharges the instance binder `Wilde.Ch13.property13_5_1` carries. -/
theorem nonempty_pureState_of_nontrivial (X : QSystem) [Nontrivial X.space] :
    Nonempty (PureState X) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X.space)
  refine ⟨⟨‖x‖⁻¹ • x, ?_⟩⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

end R50Aux

/-- **Wilde Theorem 24.3.1, the CONVERSE half** (§24.5): the quantum capacity is at most the
regularised coherent information,

`C_Q(N) ≤ Q_reg(N)`.

`NA k` is the reference extension of the `k`-fold power `blockChannel E hE k`, tied by
`IsTensorChannel id · (NA k)` as in Chapter 13; `Qreg` is the regularised limit, carried as a
hypothesis here (`exists_tendsto_and_quantumCapacity_le` below discharges it from
`Wilde.Ch24.exists_tendsto_channelCoherentInfo_div`).

**SCOPE — `[Nontrivial S.space]`.** The book states the theorem for a channel on a Hilbert space,
which is nontrivial by assumption; the binder is needed for `0 ≤ Q_reg`
(`Wilde.Ch13.property13_5_1` needs a pure state of `S^{⊗k}`), and `Real.sSup_le` needs that
non-negativity because the achievable-rate set is not known to be nonempty (`sSup ∅ = 0`).

**SCOPE — `QSystem.{0}`.** Stated for systems whose carrier is a `Type`, not at an arbitrary
universe: `State.purify`'s reference register is `QSystem.ofModel (EuclideanSpace ℂ (Fin S.dim))`,
always a `QSystem.{0}`, and the uniqueness lemmas the converse runs on bind their systems in one
universe. Every concrete system in this campaign is a `QSystem.{0}`.

**THE DIRECT HALF IS NOT PROVED HERE** and is not claimed. -/
theorem theorem24_3_1_le [Nontrivial S.space] (E : State S → State S) (hE : IsChannel E)
    (NA : (k : ℕ) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k))
    (Qreg : ℝ)
    (hQreg : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * Wilde.Ch13.channelCoherentInfo (NA k))
      atTop (𝓝 Qreg)) :
    quantumCapacity E hE ≤ Qreg := by
  classical
  have : ∀ k : ℕ, Nontrivial ((S ^⊗ₛ k).space) := fun k => nontrivial_tensorPow_space k
  have hQnn : 0 ≤ Qreg := by
    refine ge_of_tendsto' hQreg fun k => ?_
    have := R50Aux.nonempty_pureState_of_nontrivial (S ^⊗ₛ k)
    have h0 : 0 ≤ Wilde.Ch13.channelCoherentInfo (NA k) := Wilde.Ch13.property13_5_1 (hNA k)
    have : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
    exact mul_nonneg this h0
  refine Real.sSup_le ?_ hQnn
  rintro R ⟨Q, hQ, c, hfid, hrate⟩
  have : ∀ k : ℕ, Nonempty (State (S ^⊗ₛ k)) := fun k => ⟨maximallyMixedState _⟩
  set eps : ℕ → ℝ := fun m => Real.sqrt (1 - QuantumCode.fidelityMaxMix (c m) (hQ m)) with hepsdef
  have hblock : ∀ m : ℕ,
      (1 - 2 * eps m) * Real.log ((Q m).dim)
        ≤ Wilde.Ch13.channelCoherentInfo (NA m) + Wilde.Ch11.g2 (eps m) :=
    fun m => converse_block_bound m (hQ m) (c m) (hNA m)
  -- the three null sequences
  have heps : Tendsto eps atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 1 - QuantumCode.fidelityMaxMix (c m) (hQ m)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).sub hfid
    simpa [hepsdef, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp h1
  have hg2 : Tendsto (fun m : ℕ => Wilde.Ch11.g2 (eps m)) atTop (𝓝 0) := by
    simpa [Wilde.Ch11.g2_zero, Function.comp_def] using
      (Continuous.tendsto Wilde.Ch11.continuous_g2 0).comp heps
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  -- the two convergent sequences
  have hRHS : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * Wilde.Ch13.channelCoherentInfo (NA m)
      + 2 * eps m * (Real.log ((Q m).dim) / (m : ℝ))
      + Wilde.Ch11.g2 (eps m) * (m : ℝ)⁻¹) atTop (𝓝 Qreg) := by
    have h2 : Tendsto (fun m : ℕ => 2 * eps m * (Real.log ((Q m).dim) / (m : ℝ))) atTop
        (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul heps).mul hrate
    have h3 : Tendsto (fun m : ℕ => Wilde.Ch11.g2 (eps m) * (m : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hg2.mul hinv
    simpa using (hQreg.add h2).add h3
  refine le_of_tendsto_of_tendsto hrate hRHS ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkey : Real.log ((Q m).dim) / (m : ℝ)
        - 2 * eps m * (Real.log ((Q m).dim) / (m : ℝ))
      ≤ (m : ℝ)⁻¹ * Wilde.Ch13.channelCoherentInfo (NA m)
        + Wilde.Ch11.g2 (eps m) * (m : ℝ)⁻¹ :=
    calc Real.log ((Q m).dim) / (m : ℝ) - 2 * eps m * (Real.log ((Q m).dim) / (m : ℝ))
        = (m : ℝ)⁻¹ * ((1 - 2 * eps m) * Real.log ((Q m).dim)) := by ring
      _ ≤ (m : ℝ)⁻¹ * (Wilde.Ch13.channelCoherentInfo (NA m) + Wilde.Ch11.g2 (eps m)) :=
          mul_le_mul_of_nonneg_left (hblock m) (le_of_lt (inv_pos.2 hmpos))
      _ = (m : ℝ)⁻¹ * Wilde.Ch13.channelCoherentInfo (NA m)
          + Wilde.Ch11.g2 (eps m) * (m : ℝ)⁻¹ := by ring
  linarith [hkey]

/-- **The converse with its regularisation binder DISCHARGED.** `theorem24_3_1_le` takes the limit
`Qreg` and its convergence `hQreg` as hypotheses; `Wilde.Ch24.exists_tendsto_channelCoherentInfo_div`
produces the limit from the presented tower alone, so those two binders move from the hypotheses to
the conclusion.

The presented tower `NA` / `hNA` is still a hypothesis, and the DIRECT half is still absent. -/
theorem exists_tendsto_and_quantumCapacity_le [Nontrivial S.space] (E : State S → State S)
    (hE : IsChannel E)
    (NA : (k : ℕ) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)) → State ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k)))
    (hNA : ∀ k, Wilde.Ch13.IsTensorChannel id (blockChannel E hE k) (NA k)) :
    ∃ Qreg : ℝ,
      Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * Wilde.Ch13.channelCoherentInfo (NA k)) atTop (𝓝 Qreg)
        ∧ quantumCapacity E hE ≤ Qreg := by
  have : ∀ k : ℕ, Nontrivial ((S ^⊗ₛ k).space) := fun k => nontrivial_tensorPow_space k
  have hp : ∀ k : ℕ, Nonempty (PureState ((S ^⊗ₛ k) ⊗ (S ^⊗ₛ k))) := by
    intro k
    obtain ⟨ψ⟩ := R50Aux.nonempty_pureState_of_nontrivial (S ^⊗ₛ k)
    exact ⟨ψ.tmul ψ⟩
  obtain ⟨L, hL⟩ := Wilde.Ch24.exists_tendsto_channelCoherentInfo_div NA hNA hp
  have hL' : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * Wilde.Ch13.channelCoherentInfo (NA k)) atTop
      (𝓝 L) := by
    refine hL.congr fun k => ?_
    rw [div_eq_inv_mul]
  exact ⟨L, hL', theorem24_3_1_le E hE NA hNA L hL'⟩

end Wilde.Ch24
