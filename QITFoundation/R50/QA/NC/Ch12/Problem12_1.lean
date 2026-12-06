import ToMathlib.Analysis.SpecialFunctions.JointEntropy
import ToMathlib.Analysis.SpecialFunctions.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import AxQM.Core.HolevoChi
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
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
import AxQM.Postulates.API.ReducedStateComm
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.SystemIsoComm
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
import QITFoundation.R50.QA.Postulates.Measurement
import QITFoundation.R50.Wilde.Ch11.Theorem11_8_1
import Mathlib.Analysis.InnerProductSpace.Trace
import AxQM.NC.Ch12.Problem12_1


open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

noncomputable section
namespace AxQM

namespace R50Aux
set_option maxHeartbeats 800000 in
/-- Complete Kraus channels contract χ, by relative-entropy data processing. -/
theorem holevoChi_kraus_le {S T : QSystem} {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (E : κ → S →L[ℂ] T) (hE : ∑ k, adjoint (E k) ∘L E k = 1)
    (Φ : State S → State T) (hΦ : ∀ τ, (Φ τ).op = krausSumₗ E τ.op)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (ρ : ι → State S) :
    State.holevoChi p hp hsum (fun i => Φ (ρ i)) ≤ State.holevoChi p hp hsum ρ := by
  have hm : Φ (State.mix p hp hsum ρ) = State.mix p hp hsum (fun i => Φ (ρ i)) := by
    apply State.ext
    rw [hΦ, State.mix_op, map_sum]
    simp only [map_smul, State.mix_op, hΦ]
  rw [State.holevoChi_def, State.holevoChi_def, ← entropy_gain_mix, ← entropy_gain_mix]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p i = 0
  · simp [hi]
  · apply mul_le_mul_of_nonneg_left _ (hp i)
    rw [← hm]
    change (Φ (ρ i)).op.quantumRelativeEntropy (Φ (State.mix p hp hsum ρ)).op ≤ _
    rw [hΦ, hΦ]
    exact Wilde.Ch11.quantumRelativeEntropy_krausSum_le E hE
      (ρ i).isDensity.isPositive (State.mix p hp hsum ρ).isDensity.isPositive
      (support_mix p hp hsum ρ i (lt_of_le_of_ne (hp i) (Ne.symm hi)))
end R50Aux

namespace Problem12_1Aux
variable {Q : QSystem} {r : ℕ}
/-- The classical outcome distribution represented as a diagonal density operator. -/
def record (m : Measurement (Fin r) Q) (σ : State Q) : State (qudit r) :=
  State.mix (m.bornProb σ) (m.bornProb_nonneg σ) (m.sum_bornProb_eq_one σ)
    (fun y => (quditBasis y).toState)

/-- The Born rule is affine in its input state. -/
theorem bornProb_mix {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (ρ : κ → State Q) (m : Measurement (Fin r) Q) (y : Fin r) :
    m.bornProb (State.mix p hp hsum ρ) y = ∑ x, p x * m.bornProb (ρ x) y := by
  simp only [Measurement.bornProb, POVM.toPMF, State.mix_op, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_sum,
    ContinuousLinearMap.toLinearMap_smul, map_sum, map_smul,
    RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, smul_eq_mul]

/-- Recording a mixture equals mixing the recorded states. -/
theorem mix_record {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (ρ : κ → State Q) (m : Measurement (Fin r) Q) :
    State.mix p hp hsum (fun x => record m (ρ x)) = record m (State.mix p hp hsum ρ) := by
  apply State.ext
  simp only [record, State.mix_op, bornProb_mix, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The entropy of a classical record is the Shannon entropy of its probabilities. -/
theorem entropy_record (m : Measurement (Fin r) Q) (σ : State Q) :
    (record m σ).vonNeumannEntropy = Real.entropy (m.bornProb σ) :=
  State.vonNeumannEntropy_mix_toState_orthonormal _ _ _ _ (quditBasis_orthonormal r)
/-- Rank-one Kraus operators which discard the input and write the measurement outcome. -/
def recordKraus (m : Measurement (Fin r) Q) :
    Fin r × Fin (Module.finrank ℂ Q) → Q →L[ℂ] (qudit r) :=
  fun yi => rankOne ℂ (quditBasis yi.1).vec
    (adjoint (m.op yi.1) ((stdOrthonormalBasis ℂ Q) yi.2))
/-- The recording Kraus family is trace preserving. -/
theorem recordKraus_complete (m : Measurement (Fin r) Q) :
    ∑ yi, adjoint (recordKraus m yi) ∘L recordKraus m yi = 1 := by
  classical
  have h (y : Fin r) : ∑ j, adjoint (recordKraus m (y,j)) ∘L recordKraus m (y,j)
      = adjoint (m.op y) ∘L m.op y := by
    have hunit : inner ℂ (quditBasis y).vec (quditBasis y).vec = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (quditBasis y).normalized]; norm_num
    simp only [recordKraus, adjoint_rankOne, rankOne_comp_rankOne, hunit, one_smul]
    calc
      ∑ j, rankOne ℂ (adjoint (m.op y) (stdOrthonormalBasis ℂ Q j))
          (adjoint (m.op y) (stdOrthonormalBasis ℂ Q j))
        = adjoint (m.op y) ∘L (∑ j, rankOne ℂ (stdOrthonormalBasis ℂ Q j)
          (stdOrthonormalBasis ℂ Q j)) ∘L m.op y := by
            simp only [comp_finsetSum, finsetSum_comp, comp_rankOne, rankOne_comp]
      _ = _ := by rw [(stdOrthonormalBasis ℂ Q).sum_rankOne_eq_id]; simp
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  exact m.complete
/-- The recording Kraus sum produces exactly the diagonal Born distribution. -/
theorem record_op (m : Measurement (Fin r) Q) (ρ : State Q) :
    (record m ρ).op = krausSumₗ (recordKraus m) ρ.op := by
  classical
  have htrace (y : Fin r) : (m.bornProb ρ y : ℂ) =
      LinearMap.trace ℂ Q ((m.op y ∘L ρ.op ∘L adjoint (m.op y) : Q →L[ℂ] Q) : Q →ₗ[ℂ] Q) := by
    rw [m.bornProb_eq_re_trace_postOp]
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using ((Complex.nonneg_iff.mp
        ((ρ.isDensity.isPositive.conj_adjoint (m.op y)).toLinearMap.trace_nonneg)).2)
  have hterm (y : Fin r) : ∑ j, recordKraus m (y,j) ∘L ρ.op ∘L adjoint (recordKraus m (y,j))
      = (m.bornProb ρ y : ℂ) • rankOne ℂ (quditBasis y).vec (quditBasis y).vec := by
    rw [htrace, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ Q), Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    ext v
    simp only [recordKraus, adjoint_rankOne, ContinuousLinearMap.comp_apply, rankOne_apply,
      smul_smul, smul_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [map_smul, inner_smul_right, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
    rw [mul_comm]
  rw [krausSumₗ_apply, Fintype.sum_prod_type]
  simp_rw [hterm]
  rfl

/-- The Shannon chain rule expresses mutual information as an entropy difference. -/
theorem classical_bridge {κ : Type*} [Fintype κ] {r : ℕ}
    (p : κ → ℝ) (q : κ → Fin r → ℝ) (hq : ∀ x, ∑ y, q x y = 1) :
    Real.mutualInfo (fun xy : κ × Fin r => p xy.1 * q xy.1 xy.2) =
      Real.entropy (fun y => ∑ x, p x * q x y) - ∑ x, p x * Real.entropy (q x) := by
  have hf : Real.marginalFst (fun xy : κ × Fin r => p xy.1 * q xy.1 xy.2) = p := by
    funext x
    simp only [Real.marginalFst, ← Finset.mul_sum, hq, mul_one]
  have hj : Real.entropy (fun xy : κ × Fin r => p xy.1 * q xy.1 xy.2) =
      Real.entropy p + ∑ x, p x * Real.entropy (q x) := by
    simp only [Real.entropy, Fintype.sum_prod_type, Real.negMulLog_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq, one_mul]
  rw [Real.mutualInfo, hf, hj]
  change Real.entropy p + Real.entropy (fun y => ∑ x, p x * q x y) -
    (Real.entropy p + ∑ x, p x * Real.entropy (q x)) = _
  ring

end Problem12_1Aux

open Problem12_1Aux

end AxQM
