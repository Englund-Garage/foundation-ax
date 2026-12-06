/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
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
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Core.Coding.ChannelTransport

/-! # Invariance of the channel coherent information under transport along `e ⊗ e`

Ported from the Wilde formalization `Wilde/Ch13/InfoTransport.lean` (Apache-2.0); Wilde, *Quantum Information
Theory* (2nd ed.), Definition 13.5.1 (channel coherent information `Q(N)`) and Definition 11.5.1
(coherent information of a state).

`Q(N)` is a supremum over pure inputs on `A ⊗ A`; transporting the channel along the product
isomorphism `e ⊗ e` permutes those inputs (`PureState.congr`), and the state coherent information is
invariant under `e ⊗ e` (`Wilde.Core.Coding.coherentInfoOfState_congr_tmul`), so the candidate set,
hence its supremum, is unchanged.

Only the declarations the R50 packet lists are ported; the mutual-information twins of the
original file are not needed by it.
-/

namespace Wilde.Ch13

open AxQM Wilde.Core.Coding

/-- `Q(N)` is a supremum over pure inputs; `e ⊗ e` permutes them. -/
theorem channelCoherentInfoSet_transportMap {A A' : QSystem} (e : A ≃ₛ A')
    (NA : State (A ⊗ A) → State (A ⊗ A)) :
    Wilde.Ch13.channelCoherentInfoSet (transportMap (QSystem.Iso.tmul e e) NA)
      = Wilde.Ch13.channelCoherentInfoSet NA := by
  ext x
  constructor
  · rintro ⟨φ', rfl⟩
    refine ⟨φ'.congr (QSystem.Iso.tmul e e).symm, ?_⟩
    simp only [transportMap_apply, PureState.congr_toState]
    rw [← coherentInfoOfState_congr_tmul e e]
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.congr (QSystem.Iso.tmul e e), ?_⟩
    simp only [transportMap_apply, PureState.congr_toState, State.congr_symm_congr]
    exact coherentInfoOfState_congr_tmul e e _

/-- **`Q(N)` is invariant under transport of the channel along `e ⊗ e`.** -/
theorem channelCoherentInfo_transportMap {A A' : QSystem} (e : A ≃ₛ A')
    (NA : State (A ⊗ A) → State (A ⊗ A)) :
    Wilde.Ch13.channelCoherentInfo (transportMap (QSystem.Iso.tmul e e) NA)
      = Wilde.Ch13.channelCoherentInfo NA := by
  unfold Wilde.Ch13.channelCoherentInfo
  rw [channelCoherentInfoSet_transportMap]

end Wilde.Ch13
