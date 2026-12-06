/- Port of the Apache-2.0 formalization of Wilde's text by the same author.
Wilde, Quantum Information Theory, 2nd ed., Exercise 24.7.1.
This establishes coherent information in nats, not quantum capacity.
The converse uses Z-twirl absorption and the Chapter 13 entropy bound. -/
import QITFoundation.R50.Wilde.Ch21.Exercise21_6_2Achievable
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.Exercise13_4_2
import QITFoundation.R50.Wilde.Core.CQEntropy
import QITFoundation.R50.QA.Postulates.API.CompositeReducedEvolution
import AxQM.Postulates.API.RandomUnitaryEntropy
import AxQM.Postulates.API.EntropyConcavity
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
import QITFoundation.API.Entropy

open AxQM

namespace Wilde.Ch24

theorem exercise24_7_1_coherentInfo_ge (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (NA : State (qubit ⊗ qubit) → State (qubit ⊗ qubit))
    (hNA : Wilde.Ch13.IsTensorChannel id (Wilde.Ch21.qubitDephasingChannel p hp0 hp1) NA) :
    Real.log 2 - Real.binEntropy (p / 2) ≤ Wilde.Ch13.channelCoherentInfo NA := by
  have h : (NA (bellState 0 0).toState).coherentInfoOfState
      = Real.log 2 - Real.binEntropy (p / 2) := by
    rw [State.coherentInfoOfState_def,
      Wilde.Ch21.dephasingBell_right_entropy p hp0 hp1 NA hNA,
      Wilde.Ch21.dephasingBell_joint_entropy p hp0 hp1 NA hNA]
  rw [← h]
  exact Wilde.Ch13.le_channelCoherentInfo NA (bellState 0 0)

theorem vonNeumannEntropy_reducedRight_unreadState_basisMeasRight_le {S T : QSystem} {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ T.space) (ρ : State (S ⊗ T)) :
    ((Wilde.Core.basisMeasRight b S).unreadState ρ).reducedRight.vonNeumannEntropy
      ≤ ((Wilde.Core.basisMeasRight b S).unreadState ρ).vonNeumannEntropy := by
  rw [Wilde.Core.vonNeumannEntropy_unreadState_basisMeasRight,
    Wilde.Core.unreadState_basisMeasRight_eq_mix, State.reducedRight_mix]
  simp only [State.reducedRight_tmul]
  rw [State.vonNeumannEntropy_mix_toState_orthonormal _ _ _ _ b.orthonormal]
  have h : 0 ≤ ∑ i, (Wilde.Core.basisMeasRight b S).bornProb ρ i
      * (Wilde.Core.cqCond b ρ i).vonNeumannEntropy :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg ((Wilde.Core.basisMeasRight b S).bornProb_nonneg ρ i)
        (State.vonNeumannEntropy_nonneg _)
  linarith

theorem dephasingTwirl_dephasingMix (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ρ : State (qubit ⊗ qubit)) :
    Wilde.Ch13.dephasingTwirl (Wilde.Ch13.dephasingMix q hq0 hq1 ρ) = Wilde.Ch13.dephasingTwirl ρ := by
  apply State.ext
  simp only [Wilde.Ch13.dephasingTwirl, Wilde.Ch13.dephasingMix, State.mix_op, Fin.sum_univ_two,
    Wilde.Ch13.dephasingWeights, Matrix.cons_val_zero, Matrix.cons_val_one, State.evolve_mix,
    Wilde.Ch13.dephasingTensor_evolve_evolve]
  push_cast
  module

theorem vonNeumannEntropy_reducedRight_le_dephasingTwirl (σ : State (qubit ⊗ qubit)) :
    σ.reducedRight.vonNeumannEntropy ≤ (Wilde.Ch13.dephasingTwirl σ).vonNeumannEntropy := by
  have h1 : σ.reducedRight.vonNeumannEntropy
      ≤ (Wilde.Ch13.dephasingTwirl σ).reducedRight.vonNeumannEntropy := by
    have key := State.vonNeumannEntropy_le_mix_evolve (Wilde.Ch13.dephasingWeights (1 / 2))
      Wilde.Ch13.dephasingWeights_half_nonneg (Wilde.Ch13.dephasingWeights_sum _)
      ![Evolution.id, Wilde.Ch13.dephasingUnitary] σ.reducedRight
    convert key using 2
    rw [Wilde.Ch13.dephasingTwirl, Wilde.Ch13.dephasingMix, State.reducedRight_mix]
    congr 1
    funext i
    fin_cases i
    · show σ.reducedRight = Evolution.id.evolve σ.reducedRight
      exact (Evolution.evolve_id σ.reducedRight).symm
    · show (Wilde.Ch13.dephasingTensor.evolve σ).reducedRight
          = Wilde.Ch13.dephasingUnitary.evolve σ.reducedRight
      exact State.reducedRight_evolve_tmul Evolution.id Wilde.Ch13.dephasingUnitary σ
  have h2 := vonNeumannEntropy_reducedRight_unreadState_basisMeasRight_le Wilde.Ch13.qubitONB σ
  rw [← Wilde.Ch13.dephasingTwirl_eq_unreadState] at h2
  exact h1.trans h2

theorem coherentInfoOfState_dephasingMix_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ρ : State (qubit ⊗ qubit)) :
    (Wilde.Ch13.dephasingMix q hq0 hq1 ρ).coherentInfoOfState ≤ Real.log 2 - Real.binEntropy q := by
  rw [State.coherentInfoOfState_def]
  have hb := vonNeumannEntropy_reducedRight_le_dephasingTwirl (Wilde.Ch13.dephasingMix q hq0 hq1 ρ)
  rw [dephasingTwirl_dephasingMix] at hb
  have hc := Wilde.Ch13.vonNeumannEntropy_dephasingTwirl_sub_le q hq0 hq1 ρ
  linarith

theorem exercise24_7_1_coherentInfo_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (NA : State (qubit ⊗ qubit) → State (qubit ⊗ qubit))
    (hNA : Wilde.Ch13.IsTensorChannel id (Wilde.Ch21.qubitDephasingChannel p hp0 hp1) NA) :
    Wilde.Ch13.channelCoherentInfo NA ≤ Real.log 2 - Real.binEntropy (p / 2) := by
  rw [Wilde.Ch21.qubitDephasing_eq_book p hp0 hp1] at hNA
  refine csSup_le ⟨_, bellState 0 0, rfl⟩ ?_
  rintro x ⟨φ, rfl⟩
  dsimp only
  rw [Wilde.Ch13.isTensorChannel_dephasing_apply (p / 2) (by linarith) (by linarith) NA hNA]
  exact coherentInfoOfState_dephasingMix_le (p / 2) (by linarith) (by linarith) φ.toState

theorem exercise24_7_1_coherentInfo (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (NA : State (qubit ⊗ qubit) → State (qubit ⊗ qubit))
    (hNA : Wilde.Ch13.IsTensorChannel id (Wilde.Ch21.qubitDephasingChannel p hp0 hp1) NA) :
    Wilde.Ch13.channelCoherentInfo NA = Real.log 2 - Real.binEntropy (p / 2) :=
  le_antisymm (exercise24_7_1_coherentInfo_le p hp0 hp1 NA hNA)
    (exercise24_7_1_coherentInfo_ge p hp0 hp1 NA hNA)

end Wilde.Ch24
