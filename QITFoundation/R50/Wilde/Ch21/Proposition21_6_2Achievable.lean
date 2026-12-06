/- Port of the supplied upstream-Wilde Apache-2.0 source; Wilde QIT §21.6.
This module proves the diagonal-input and basis-action identities only; it makes no capacity claim. -/
import QITFoundation.R50.QA.Postulates.StateSpace
import ToMathlib.Analysis.InnerProductSpace.OperatorSumChoiKraus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Wilde.Ch21.AmpDampTensorChannel
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import QITFoundation.Core
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import ToMathlib.Analysis.SpecialFunctions.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import ToMathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fin.VecNotation
import ToMathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap

open AxQM ContinuousLinearMap InnerProductSpace

noncomputable section
namespace Wilde.Ch21

/-- The computational-basis mixture `diag(1-t,t)` (Wilde §21.6). -/
def adDiag (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : State qubit :=
  State.mix ![1 - t, t]
    (Fin.forall_fin_two.mpr ⟨by show (0 : ℝ) ≤ 1 - t; linarith, by show (0 : ℝ) ≤ t; exact ht0⟩)
    (by rw [Fin.sum_univ_two]; show (1 - t) + t = 1; ring) (fun i => (qubitBasis i).toState)

theorem adDiag_entropy (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (adDiag t ht0 ht1).vonNeumannEntropy = Real.binEntropy t := by
  rw [adDiag, State.vonNeumannEntropy_mix_toState_orthonormal _ _ _ _ qubitBasis_vec_orthonormal]
  have h : ![1 - t, t] = ![1 - t, 1 - (1 - t)] := by funext i; fin_cases i <;> simp
  rw [h, Real.entropy_fin_two_eq_binEntropy, Real.binEntropy_one_sub]

theorem adDiag_op (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (adDiag t ht0 ht1).op = ((1 - t : ℝ) : ℂ) • rankOne ℂ (qubitBasis 0).vec (qubitBasis 0).vec
      + ((t : ℝ) : ℂ) • rankOne ℂ (qubitBasis 1).vec (qubitBasis 1).vec := by
  rw [adDiag, State.mix_op, Fin.sum_univ_two]
  simp only [PureState.toState_op]
  rfl

/-- The operator basis is the computational pure-state basis. -/
theorem qb_eq_qubitBasis_vec (i : Fin 2) : qb i = (qubitBasis i).vec :=
  EuclideanSpace.basisFun_apply (Fin 2) ℂ i

@[simp] theorem adKraus_zero_apply_zero (γ : ℝ) :
    adKraus γ 0 (qubitBasis 0).vec = (qubitBasis 0).vec := by
  simp only [← qb_eq_qubitBasis_vec]; simp [adKraus]

@[simp] theorem adKraus_zero_apply_one (γ : ℝ) :
    adKraus γ 0 (qubitBasis 1).vec = (Real.sqrt (1 - γ) : ℂ) • (qubitBasis 1).vec := by
  simp only [← qb_eq_qubitBasis_vec]; simp [adKraus]

@[simp] theorem adKraus_one_apply_zero (γ : ℝ) :
    adKraus γ 1 (qubitBasis 0).vec = 0 := by
  simp only [← qb_eq_qubitBasis_vec]; simp [adKraus]

@[simp] theorem adKraus_one_apply_one (γ : ℝ) :
    adKraus γ 1 (qubitBasis 1).vec = (Real.sqrt γ : ℂ) • (qubitBasis 0).vec := by
  simp only [← qb_eq_qubitBasis_vec]; simp [adKraus]

theorem rankOne_zero_self :
    (rankOne ℂ (0 : qubit.space) (0 : qubit.space) : qubit.space →L[ℂ] qubit.space) = 0 := by
  have h := InnerProductSpace.rankOne_smul_smul_self (𝕜 := ℂ) (0 : ℂ) (qubitBasis 0).vec
  rw [zero_smul] at h
  rw [h, show ((0 : ℂ) * (starRingEnd ℂ) 0) = 0 by simp, zero_smul]

/-- Amplitude damping multiplies the excited population by `1-γ`. -/
theorem ampDampState_adDiag (γ t : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ampDampState γ hγ0 hγ1 (adDiag t ht0 ht1)
      = adDiag ((1 - γ) * t) (by nlinarith) (by nlinarith) := by
  apply State.ext
  rw [ampDampState_op γ hγ0 hγ1, adSuperop, krausSumₗ_apply, Fin.sum_univ_two, adDiag_op,
    adDiag_op]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_rankOne_self_comp_adjoint, adKraus_zero_apply_zero,
    adKraus_zero_apply_one, adKraus_one_apply_zero, adKraus_one_apply_one,
    InnerProductSpace.rankOne_smul_smul_self, Complex.conj_ofReal, rankOne_zero_self,
    smul_zero, zero_add]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - γ by linarith), Real.mul_self_sqrt hγ0,
    smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  match_scalars <;> ring

end Wilde.Ch21
end
