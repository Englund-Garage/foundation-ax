/- Port of the supplied upstream-Wilde Apache-2.0 source. Wilde §21.6, Exercise 21.6.2 (achievability
half): the entropy computation for the dephasing channel on the Bell input `Φ⁺`.

Chapter 21's `qubitDephasingChannel p` is `ρ ↦ (1 − p/2)ρ + (p/2)ZρZ` and Chapter 13's
`dephasingChannelBook q` is `ρ ↦ (1−q)ρ + qZρZ`, so `qubitDephasingChannel p =
dephasingChannelBook (p/2)` (`qubitDephasing_eq_book`). Chapter 13 already computes
`(id ⊗ Δ_q)(Φ⁺)` as a mixture over the Bell family `bellPhiFamily`; with N&C Exercise 2.75 (both
marginals of a Bell state are maximally mixed) and N&C Theorem 11.10 (the entropy of an orthonormal
mixture is the Shannon entropy of the weights) this gives the output, joint and marginal entropies. -/
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.NC.Ch2.Exercise2_75
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.BellBasis
import AxQM.Postulates.API.Qubit
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.API.MaximallyMixed
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.QA.Postulates.Evolution
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import QITFoundation.R50.QA.Postulates.API.EntropyComposite
import QITFoundation.R50.QA.Postulates.API.Teleportation
import QITFoundation.R50.Wilde.Ch13.Exercise13_4_2_Dephasing
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Ch21.DephasingChannel

open AxQM

namespace Wilde.Ch21
variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- The two-element Bell family `{Φ⁺, Φ⁻}` of Chapter 13 is orthonormal. -/
theorem bellPhiFamily_orthonormal :
    Orthonormal ℂ (fun i => (Wilde.Ch13.bellPhiFamily i).vec) := by
  have h : (fun i : Fin 2 => (Wilde.Ch13.bellPhiFamily i).vec)
      = (fun q : Fin 2 × Fin 2 => (bellState q.1 q.2).vec) ∘ ![(0,0),(1,0)] := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact bellState_orthonormal.comp _ (by decide)

/-- Chapter 21's dephasing channel at `p` is Chapter 13's book dephasing channel at `p/2`. -/
theorem qubitDephasing_eq_book :
    Wilde.Ch21.qubitDephasingChannel p hp0 hp1
      = Wilde.Ch13.dephasingChannelBook (p / 2) (by linarith) (by linarith) := by
  funext σ
  apply State.ext
  rw [Wilde.Ch21.qubitDephasingChannel_op, Wilde.Ch13.dephasingChannelBook_eq_mix,
    State.mix_op, Fin.sum_univ_two]
  simp only [Wilde.Ch13.dephasingWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Wilde.Ch13.dephasingUnitary_evolve]

/-- The reference-extended dephasing channel sends `Φ⁺` to the Bell mixture with weights
`(1 − p/2, p/2)`. -/
theorem dephasingBell_out
    (NR : State (qubit ⊗ qubit) → State (qubit ⊗ qubit))
    (hNR : Wilde.Ch13.IsTensorChannel id (Wilde.Ch21.qubitDephasingChannel p hp0 hp1) NR) :
    NR (bellState 0 0).toState
      = State.mix (Wilde.Ch13.dephasingWeights (p/2))
          (Wilde.Ch13.dephasingWeights_nonneg (by linarith) (by linarith))
          (Wilde.Ch13.dephasingWeights_sum (p/2))
          (fun i => (Wilde.Ch13.bellPhiFamily i).toState) := by
  rw [qubitDephasing_eq_book p hp0 hp1] at hNR
  exact Wilde.Ch13.dephasing_tensor_bellState (p/2) (by linarith) (by linarith) NR hNR

/-- The joint output entropy on `Φ⁺` is `h₂(p/2)`. -/
theorem dephasingBell_joint_entropy
    (NR : State (qubit ⊗ qubit) → State (qubit ⊗ qubit))
    (hNR : Wilde.Ch13.IsTensorChannel id (Wilde.Ch21.qubitDephasingChannel p hp0 hp1) NR) :
    (NR (bellState 0 0).toState).vonNeumannEntropy = Real.binEntropy (p / 2) := by
  rw [dephasingBell_out p hp0 hp1 NR hNR,
    State.vonNeumannEntropy_mix_toState_orthonormal _ _ _ _ bellPhiFamily_orthonormal,
    Wilde.Ch13.entropy_dephasingWeights]

/-- The channel-side output marginal on `Φ⁺` is maximally mixed, so its entropy is `log 2`. -/
theorem dephasingBell_right_entropy
    (NR : State (qubit ⊗ qubit) → State (qubit ⊗ qubit))
    (hNR : Wilde.Ch13.IsTensorChannel id (Wilde.Ch21.qubitDephasingChannel p hp0 hp1) NR) :
    (NR (bellState 0 0).toState).reducedRight.vonNeumannEntropy = Real.log 2 := by
  have := instNontrivialSpaceQubit
  rw [dephasingBell_out p hp0 hp1 NR hNR, State.reducedRight_mix]
  have h : (fun i => ((Wilde.Ch13.bellPhiFamily i).toState).reducedRight)
      = fun _ => maximallyMixedState qubit := by
    funext i; fin_cases i <;> exact bellState_reducedRight _ _
  rw [h, State.mix_const, State.vonNeumannEntropy_maximallyMixed, finrank_qubit_space]
  norm_num

end Wilde.Ch21
