import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import QITFoundation.R50.QA.NC.Ch2.Exercise2_81
import QITFoundation.R50.QA.NC.Ch12.CoherentInformation
import AxQM.Postulates.API.MeasureObservableRegister
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.ReducedStateComm
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.API.GateCommute
import QITFoundation.R50.QA.Postulates.API.CompositeReducedEvolution
import AxQM.Postulates.API.LeftPairGate
import QITFoundation.R50.Wilde.Core.RefPurifyTransport
import QITFoundation.R50.Wilde.Core.DilatedChannelRename

/-! # Purification rotation

Ported from the Apache-2.0 upstream-Wilde source supplied in the lane packet.
Equal-reference purification uniqueness and local-unitary invariance transport
coherent information from the canonical purification to any purification.
-/

namespace Wilde.Core

open AxQM

/-- Equal right marginals of pure states differ by a left-factor unitary
(Nielsen & Chuang, Exercise 2.81, conjugated by the tensor swap). -/
theorem exists_evolution_tmul_id_evolvePure_eq_of_reducedRight_eq {S R : QSystem}
    (ψ φ : PureState (S ⊗ R)) (h : ψ.toState.reducedRight = φ.toState.reducedRight) :
    ∃ V : Evolution S, φ = (V.tmul (Evolution.id (S := R))).evolvePure ψ := by
  obtain ⟨V, hV⟩ :=
    PureState.exists_evolution_tmul_id_evolvePure_eq
      (ψ.congr (QSystem.Iso.comm S R)) (φ.congr (QSystem.Iso.comm S R)) (by
        rw [PureState.congr_toState, PureState.congr_toState,
          ← State.reducedRight_congr_comm, ← State.reducedRight_congr_comm]
        exact h)
  refine ⟨V, ?_⟩
  have key : ((V.tmul (Evolution.id (S := R))).evolvePure ψ).congr (QSystem.Iso.comm S R)
      = φ.congr (QSystem.Iso.comm S R) := by
    rw [← Evolution.congr_evolvePure_congr, Evolution.tmul_congr_comm]
    exact hV.symm
  have h2 := congrArg (fun ξ => ξ.congr (QSystem.Iso.comm S R).symm) key
  rwa [PureState.congr_symm_congr, PureState.congr_symm_congr, eq_comm] at h2

/-- A right-factor dilation commutes with a unitary on the untouched left factor. -/
theorem dilatedChannelOnRight_evolve_tmul_id {A B C : QSystem} (V : Evolution A)
    (ρ : State (A ⊗ B)) (U : Evolution (B ⊗ C)) (ω : PureState C) :
    ((V.tmul (Evolution.id (S := B))).evolve ρ).dilatedChannelOnRight U ω
      = (V.tmul (Evolution.id (S := B))).evolve (ρ.dilatedChannelOnRight U ω) := by
  have hG := Evolution.congr_assoc_symm_onLeft_onLeft (S := B) (T := C) V
  simp only [Evolution.onLeft] at hG
  have hG' : (V.tmul (Evolution.id (S := B ⊗ C))).congr (QSystem.assoc A B C)
      = (V.tmul (Evolution.id (S := B))).tmul (Evolution.id (S := C)) := by
    rw [← hG, Evolution.congr_congr_symm]
  have hcomm := Evolution.onLeft_comm_onRight (S := A) (T := B ⊗ C) V U
  simp only [Evolution.onLeft, Evolution.onRight] at hcomm
  have hadj : (((V.tmul (Evolution.id (S := B))).evolve ρ).tmul ω.toState)
      = ((V.tmul (Evolution.id (S := B))).tmul (Evolution.id (S := C))).evolve
          (ρ.tmul ω.toState) := by
    rw [Evolution.tmul_evolve, Evolution.evolve_id]
  unfold State.dilatedChannelOnRight
  rw [hadj,
    ← Evolution.congr_evolve_congr (QSystem.assoc A B C).symm
      ((V.tmul (Evolution.id (S := B))).tmul (Evolution.id (S := C))) (ρ.tmul ω.toState),
    hG, ← Evolution.evolve_comp, ← hcomm, Evolution.evolve_comp,
    ← Evolution.congr_evolve_congr (QSystem.assoc A B C) (V.tmul (Evolution.id (S := B ⊗ C))),
    hG', State.reducedLeft_evolve_tmul_id]

/-- Coherent information of the dilated output is invariant under a reference unitary. -/
theorem coherentInfoOfState_dilatedChannelOnRight_evolve_tmul_id {A B C : QSystem} (V : Evolution A)
    (ρ : State (A ⊗ B)) (U : Evolution (B ⊗ C)) (ω : PureState C) :
    (((V.tmul (Evolution.id (S := B))).evolve ρ).dilatedChannelOnRight U ω).coherentInfoOfState
      = (ρ.dilatedChannelOnRight U ω).coherentInfoOfState := by
  rw [dilatedChannelOnRight_evolve_tmul_id, State.coherentInfoOfState_def,
    State.coherentInfoOfState_def, State.reducedRight_evolve_tmul, Evolution.evolve_id,
    State.vonNeumannEntropy_evolve]

/-- A pure input's dilated coherent information depends only on its right marginal
(Wilde, Definition 13.5.1). -/
theorem coherentInfoOfState_dilatedChannelOnRight_eq_coherentInfo_of_reducedRight_eq
    {A E : QSystem} (φ : PureState (A ⊗ A)) (ρ : State A) (hρ : φ.toState.reducedRight = ρ)
    (U : Evolution (A ⊗ E)) (ω : PureState E) :
    (φ.toState.dilatedChannelOnRight U ω).coherentInfoOfState = ρ.coherentInfo U ω := by
  obtain ⟨V, hV⟩ := exists_evolution_tmul_id_evolvePure_eq_of_reducedRight_eq
    (refPurifyOn ρ) φ (by rw [refPurifyOn_reducedRight, hρ])
  have hren : State.coherentInfoOfState ((refPurifyOn ρ).toState.dilatedChannelOnRight U ω)
      = State.coherentInfoOfState ((State.refPurify ρ).toState.dilatedChannelOnRight U ω) := by
    rw [State.coherentInfoOfState_def, State.coherentInfoOfState_def,
      State.reducedRight_dilatedChannelOnRight, State.reducedRight_dilatedChannelOnRight,
      refPurifyOn_reducedRight, State.refPurify_reducedRight,
      vonNeumannEntropy_dilatedChannelOnRight_refPurifyOn]
  rw [hV, toState_evolvePure, coherentInfoOfState_dilatedChannelOnRight_evolve_tmul_id, hren,
    State.coherentInfoOfState_def, State.reducedRight_dilatedChannelOnRight,
    State.refPurify_reducedRight, State.coherentInfo, State.entropyExchange]

end Wilde.Core
