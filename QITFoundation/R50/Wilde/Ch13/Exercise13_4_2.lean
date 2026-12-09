/- Wilde, Quantum Information Theory (2nd ed.), Exercise 13.4.2.
Entropy comparison via the binary symmetric channel. Port of the Apache-2.0 Wilde formalization. -/
import QITFoundation.R50.Mathlib.Algebra.Algebra.Defs
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Core.HolevoChi
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import QITFoundation.Core
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.API.EntropyJointTheorem
import ToMathlib.Analysis.InnerProductSpace.RankOneProjector
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.Qubit
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import QITFoundation.R50.Wilde.Ch13.Exercise13_4_2_Dephasing

namespace Wilde.Ch13
open AxQM

theorem dephasingWeights_half_nonneg : ∀ i, 0 ≤ dephasingWeights (1 / 2) i :=
  dephasingWeights_nonneg (by norm_num) (by norm_num)

theorem entropy_dephasingWeights_half : Real.entropy (dephasingWeights (1 / 2)) = Real.log 2 := by
  rw [entropy_dephasingWeights, one_div, Real.binEntropy_two_inv]

noncomputable def dephasingPair (ρ : State (qubit ⊗ qubit)) : Fin 2 → State (qubit ⊗ qubit) :=
  ![ρ, dephasingTensor.evolve ρ]

theorem dephasingMix_eq_mix_dephasingPair (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    dephasingMix p hp0 hp1 ρ = State.mix (dephasingWeights p)
      (dephasingWeights_nonneg hp0 hp1) (dephasingWeights_sum p) (dephasingPair ρ) := rfl

theorem dephasingTwirl_eq_mix_dephasingPair (ρ : State (qubit ⊗ qubit)) :
    dephasingTwirl ρ = State.mix (dephasingWeights (1 / 2)) dephasingWeights_half_nonneg
      (dephasingWeights_sum _) (dephasingPair ρ) := rfl

def bscRow (p : ℝ) : Fin 2 → Fin 2 → ℝ := ![dephasingWeights p, dephasingWeights (1 - p)]

theorem bscRow_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin 2) : ∀ i, 0 ≤ bscRow p y i := by
  fin_cases y
  · exact dephasingWeights_nonneg hp0 hp1
  · exact dephasingWeights_nonneg (by linarith) (by linarith)

theorem bscRow_sum (p : ℝ) (y : Fin 2) : ∑ i, bscRow p y i = 1 := by
  fin_cases y <;> exact dephasingWeights_sum _

theorem entropy_bscRow (p : ℝ) (y : Fin 2) : Real.entropy (bscRow p y) = Real.binEntropy p := by
  fin_cases y
  · exact entropy_dephasingWeights p
  · exact (entropy_dephasingWeights (1 - p)).trans (Real.binEntropy_one_sub p)

noncomputable def bscCQState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) (y : Fin 2) :
    State (qudit (Fintype.card (Fin 2)) ⊗ (qubit ⊗ qubit)) :=
  State.holevoCQState (bscRow p y) (bscRow_nonneg hp0 hp1 y) (bscRow_sum p y) (dephasingPair ρ)

theorem vonNeumannEntropy_bscCQState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) (y : Fin 2) :
    (bscCQState p hp0 hp1 ρ y).vonNeumannEntropy = Real.binEntropy p + ρ.vonNeumannEntropy := by
  rw [bscCQState, State.vonNeumannEntropy_holevoCQState, entropy_bscRow, Fin.sum_univ_two]
  simp only [dephasingPair, Matrix.cons_val_zero, Matrix.cons_val_one, State.vonNeumannEntropy_evolve]
  have h := bscRow_sum p y
  rw [Fin.sum_univ_two] at h
  rw [← add_mul, h, one_mul]

theorem mix_bscCQState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    State.mix (dephasingWeights (1 / 2)) dephasingWeights_half_nonneg (dephasingWeights_sum _)
        (bscCQState p hp0 hp1 ρ)
      = State.holevoCQState (dephasingWeights (1 / 2)) dephasingWeights_half_nonneg
          (dephasingWeights_sum _) (dephasingPair ρ) := by
  apply State.ext
  simp only [State.mix_op, bscCQState, State.holevoCQState, Fin.sum_univ_two, bscRow, dephasingWeights,
    Matrix.cons_val_zero, Matrix.cons_val_one, dephasingPair]
  push_cast
  module

theorem reducedRight_bscCQState_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    (bscCQState p hp0 hp1 ρ 0).reducedRight = dephasingMix p hp0 hp1 ρ := by
  rw [bscCQState, State.holevoCQState_reducedRight, dephasingMix_eq_mix_dephasingPair]; rfl

theorem reducedRight_bscCQState_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    (bscCQState p hp0 hp1 ρ 1).reducedRight = dephasingTensor.evolve (dephasingMix p hp0 hp1 ρ) := by
  rw [bscCQState, State.holevoCQState_reducedRight, dephasingMix, State.evolve_mix]
  apply State.ext
  simp only [State.mix_op, Fin.sum_univ_two, bscRow, dephasingWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    dephasingPair, dephasingTensor_evolve_evolve]
  push_cast
  module

theorem holevoChi_bscCQState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    State.holevoChi (dephasingWeights (1 / 2)) dephasingWeights_half_nonneg (dephasingWeights_sum _)
        (bscCQState p hp0 hp1 ρ) = Real.log 2 - Real.binEntropy p := by
  rw [State.holevoChi_def, mix_bscCQState, State.vonNeumannEntropy_holevoCQState, entropy_dephasingWeights_half,
    Fin.sum_univ_two, Fin.sum_univ_two, vonNeumannEntropy_bscCQState, vonNeumannEntropy_bscCQState]
  simp only [dephasingPair, dephasingWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    State.vonNeumannEntropy_evolve]
  ring

theorem holevoChi_reducedRight_bscCQState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    State.holevoChi (dephasingWeights (1 / 2)) dephasingWeights_half_nonneg (dephasingWeights_sum _)
        (fun y => (bscCQState p hp0 hp1 ρ y).reducedRight)
      = (dephasingTwirl ρ).vonNeumannEntropy - (dephasingMix p hp0 hp1 ρ).vonNeumannEntropy := by
  rw [State.holevoChi_def, ← State.reducedRight_mix, mix_bscCQState, State.holevoCQState_reducedRight,
    Fin.sum_univ_two, reducedRight_bscCQState_zero, reducedRight_bscCQState_one, State.vonNeumannEntropy_evolve,
    ← dephasingTwirl_eq_mix_dephasingPair]
  simp only [dephasingWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem vonNeumannEntropy_dephasingTwirl_sub_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State (qubit ⊗ qubit)) :
    (dephasingTwirl ρ).vonNeumannEntropy - (dephasingMix p hp0 hp1 ρ).vonNeumannEntropy
      ≤ Real.log 2 - Real.binEntropy p := by
  have hχ := State.holevoChi_reducedRight_le (dephasingWeights (1 / 2)) dephasingWeights_half_nonneg
    (dephasingWeights_sum _) (bscCQState p hp0 hp1 ρ)
  rw [holevoChi_bscCQState, holevoChi_reducedRight_bscCQState] at hχ
  exact hχ

end Wilde.Ch13
