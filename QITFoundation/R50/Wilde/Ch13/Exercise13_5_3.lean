/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import AxQM.Postulates.API.CompositeState
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.Wilde.Core.InterchangeMutualInfo
import QITFoundation.R50.Wilde.Core.TensorChannelRegroup

/-! # Wilde Exercise 13.5.3
Superadditivity of channel coherent information, using a regrouped product pure input.
Ported from the Apache-2.0 formalization of Wilde's text by the same author; Wilde, second edition, §13.5.
-/

namespace Wilde.Ch13

open AxQM

variable {A B : QSystem}

/-- Coherent information is additive on a product regrouped by interchange. -/
theorem coherentInfoOfState_congr_interchange_tmul (σ : State (A ⊗ A)) (τ : State (B ⊗ B)) :
    (State.congr (QSystem.Iso.interchange A A B B) (σ.tmul τ)).coherentInfoOfState
      = σ.coherentInfoOfState + τ.coherentInfoOfState := by
  rw [State.coherentInfoOfState_def, State.coherentInfoOfState_def, State.coherentInfoOfState_def,
    Wilde.Core.reducedRight_congr_interchange_tmul, State.vonNeumannEntropy_congr,
    State.vonNeumannEntropy_tmul, State.vonNeumannEntropy_tmul]
  ring

/-- A regrouped product pure input gives a lower bound on channel coherent information. -/
theorem coherentInfoOfState_le_channelCoherentInfo_of_regroup
    {NA : State (A ⊗ A) → State (A ⊗ A)} {MB : State (B ⊗ B) → State (B ⊗ B)}
    {NMR : State ((A ⊗ B) ⊗ (A ⊗ B)) → State ((A ⊗ B) ⊗ (A ⊗ B))}
    (hreg : ∀ (φ : PureState (A ⊗ A)) (ψ : PureState (B ⊗ B)),
      NMR (State.congr (QSystem.Iso.interchange A A B B) (φ.toState.tmul ψ.toState))
        = State.congr (QSystem.Iso.interchange A A B B) ((NA φ.toState).tmul (MB ψ.toState)))
    (φ : PureState (A ⊗ A)) (ψ : PureState (B ⊗ B)) :
    (NA φ.toState).coherentInfoOfState + (MB ψ.toState).coherentInfoOfState ≤ channelCoherentInfo NMR := by
  have h := le_channelCoherentInfo NMR (PureState.congr (QSystem.Iso.interchange A A B B) (φ ⊗ ψ))
  rwa [PureState.congr_toState, PureState.toState_tmul, hreg φ ψ,
    coherentInfoOfState_congr_interchange_tmul] at h

/-- Wilde Exercise 13.5.3: coherent information is superadditive for tensor channels. -/
theorem exercise13_5_3 [Nonempty (PureState (A ⊗ A))] [Nonempty (PureState (B ⊗ B))]
    {N : State A → State A} {M : State B → State B}
    {NA : State (A ⊗ A) → State (A ⊗ A)} (hNA : IsTensorChannel id N NA)
    {MB : State (B ⊗ B) → State (B ⊗ B)} (hMB : IsTensorChannel id M MB)
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNM : IsTensorChannel N M NM)
    {NMR : State ((A ⊗ B) ⊗ (A ⊗ B)) → State ((A ⊗ B) ⊗ (A ⊗ B))} (hNMR : IsTensorChannel id NM NMR) :
    channelCoherentInfo NA + channelCoherentInfo MB ≤ channelCoherentInfo NMR := by
  have hreg : ∀ (φ : PureState (A ⊗ A)) (ψ : PureState (B ⊗ B)),
      NMR (State.congr (QSystem.Iso.interchange A A B B) (φ.toState.tmul ψ.toState))
        = State.congr (QSystem.Iso.interchange A A B B) ((NA φ.toState).tmul (MB ψ.toState)) :=
    fun φ ψ => Wilde.Core.eq_congr_interchange_of_forall_tmul
      hNA.1 hMB.1 hNMR.1 hNA.2 hMB.2 hNMR.2 hNM.2 φ.toState ψ.toState
  have hA : ∀ ψ : PureState (B ⊗ B),
      channelCoherentInfo NA ≤ channelCoherentInfo NMR - (MB ψ.toState).coherentInfoOfState := by
    intro ψ
    refine csSup_le (Set.range_nonempty _) ?_
    rintro x ⟨φ, rfl⟩
    have := coherentInfoOfState_le_channelCoherentInfo_of_regroup hreg φ ψ
    linarith
  have hB : channelCoherentInfo MB ≤ channelCoherentInfo NMR - channelCoherentInfo NA := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro y ⟨ψ, rfl⟩
    have := hA ψ
    linarith
  linarith

end Wilde.Ch13
