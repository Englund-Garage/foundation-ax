/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import ToMathlib.Analysis.SpecialFunctions.JointEntropy
import ToMathlib.Analysis.SpecialFunctions.ShannonEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import AxQM.Concrete.PauliEigenvectors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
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
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.CompositeMeasurement
import AxQM.Postulates.API.Qubit
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import AxQM.Postulates.API.RelativePhase
import AxQM.Postulates.API.SquareRootMeasurement
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.Postulates.Measurement
import QITFoundation.R50.Wilde.Ch04.Definition4_3_2
import QITFoundation.R50.Wilde.Ch04.QubitBases
import QITFoundation.R50.Wilde.Ch11.Exercise11_5_3
import QITFoundation.R50.Wilde.Ch11.Exercise11_9_5
import QITFoundation.R50.Wilde.Ch11.Exercise11_9_8
import QITFoundation.R50.Wilde.Ch11.GammaDilation
import QITFoundation.R50.Wilde.Ch11.Theorem11_9_5
import QITFoundation.R50.Wilde.Core.CondEntropy
import QITFoundation.R50.Wilde.Core.Fano
import QITFoundation.R50.Wilde.Core.SqrtRankOne

/-!
# BB84 uncertainty and entanglement bounds

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Applications/BB84EUR.lean` (Apache-2.0) for the R50
rebuild. Wilde, *Quantum Information Theory* (2nd ed.): Theorem 11.9.5 (uncertainty principle with
quantum memory), Exercise 11.5.3 (duality of conditional entropy), Exercise 11.9.5 (separable states
have nonnegative conditional entropy), the Holevo bound (Nielsen & Chuang Problem 12.1) and the
Fano inequality (Wilde §2.2).

Entropies are in nats. Memories use `QSystem.{0}`, the same universe as the concrete qubit and the
uncertainty-with-memory theorem. The X basis reuses Chapter 4's orthonormal basis; measurement and
conditional entropy use the same carriers as Theorem 11.9.5. The overlap is exactly one half, rather
than merely bounded by one half.

## Main results

* `qubit_eur`: `log 2 + H(A|B)_ρ ≤ H(Z|B) + H(X|B)` for the computational and X measurements.
* `measured_condEntropy_le_binEntropy`: Holevo plus Fano bounds `H(Z|B)` by `h₂(error rate)`.
* `bb84_bound`, `bb84_eve_bound`: `log 2 − h₂(e_Z) − h₂(e_X) ≤ −H(A|B) = H(A|E)`.
* `bb84_entangled_and_condEntropy_pos`: at most 10% error in both bases gives `H(A|E) > 0` and an
  entangled shared state.

The source's auxiliary declarations not needed by these (`eve_condEntropy_ge`,
`jointLaw_eq_cascadeBorn`, `jointLaw_nonneg`, `errorRate_nonneg`, `errorRate_le_one`) are not ported.
-/

open AxQM ContinuousLinearMap InnerProductSpace
open Wilde.Ch11
open scoped TensorProduct InnerProductSpace

set_option synthInstance.maxHeartbeats 100000

noncomputable section
namespace Wilde.Applications.BB84EUR

/-- The X basis, ordered as `|+⟩, |−⟩`. -/
def xBasis : OrthonormalBasis (Fin 2) ℂ (qudit 2).space := Wilde.Ch04.qubitXBasis

@[simp] theorem xBasis_zero : xBasis 0 = qubitPlus.vec := by
  exact (Wilde.Ch04.qubitXBasis_apply 0).trans
    (Wilde.Ch04.qubitXVec_zero.trans (by rw [qubitPlus_vec_eq_smul_add]; rfl))

@[simp] theorem xBasis_one : xBasis 1 = qubitMinus.vec := by
  exact (Wilde.Ch04.qubitXBasis_apply 1).trans
    (Wilde.Ch04.qubitXVec_one.trans (by rw [qubitMinus_vec_eq_smul_sub]; rfl))

/-- Alice's computational-basis POVM. -/
def zPOVM : POVM (Fin 2) ℂ (qudit 2).space := POVM.ofOrthonormalBasis (regBasis 2)
/-- Alice's complementary-basis POVM. -/
def xPOVM : POVM (Fin 2) ℂ (qudit 2).space := POVM.ofOrthonormalBasis xBasis

/-- The square-root measurement of a basis POVM is its projective measurement. -/
theorem basis_measurement_op (b : OrthonormalBasis (Fin 2) ℂ (qudit 2).space) (i : Fin 2) :
    (Measurement.ofPOVM (POVM.ofOrthonormalBasis b)).op i = rankOne ℂ (b i) (b i) := by
  rw [Measurement.ofPOVM_op, POVM.ofOrthonormalBasis_elements,
    Wilde.Core.cfc_real_sqrt_rankOne_self, b.orthonormal.1 i]
  simpa only [inv_one, Complex.ofReal_one] using (one_smul ℂ (rankOne ℂ (b i) (b i)))

/-- Every computational/X overlap has squared modulus one half. -/
theorem z_x_overlap (i j : Fin 2) :
    ‖inner ℂ (regBasis 2 i) (xBasis j)‖ ^ 2 = 1 / 2 := by
  fin_cases j
  · calc
      _ = ‖inner ℂ (regBasis 2 i) qubitPlus.vec‖ ^ 2 :=
        congrArg (fun v : (qudit 2).space => ‖inner ℂ (regBasis 2 i) v‖ ^ 2) xBasis_zero
      _ = ‖inner ℂ (qubitBasis i).vec qubitPlus.vec‖ ^ 2 :=
        congrArg (fun v : (qudit 2).space => ‖inner ℂ v qubitPlus.vec‖ ^ 2) (regBasis_apply 2 i)
      _ = _ := by
        rw [inner_qubitBasis_qubitPlus]
        fin_cases i <;> simpa [Concrete.xPlus] using Concrete.norm_invSqrt2_sq
  · calc
      _ = ‖inner ℂ (regBasis 2 i) qubitMinus.vec‖ ^ 2 :=
        congrArg (fun v : (qudit 2).space => ‖inner ℂ (regBasis 2 i) v‖ ^ 2) xBasis_one
      _ = ‖inner ℂ (qubitBasis i).vec qubitMinus.vec‖ ^ 2 :=
        congrArg (fun v : (qudit 2).space => ‖inner ℂ v qubitMinus.vec‖ ^ 2) (regBasis_apply 2 i)
      _ = _ := by
        rw [inner_qubitBasis_qubitMinus]
        fin_cases i <;> simpa [Concrete.xMinus] using Concrete.norm_invSqrt2_sq

/-- All four products of the square-root measurement operators have norm squared one half. -/
theorem z_x_op_norm (i j : Fin 2) :
    ‖((Measurement.ofPOVM zPOVM).op i).comp ((Measurement.ofPOVM xPOVM).op j)‖ ^ 2 = 1 / 2 := by
  change ‖((Measurement.ofPOVM (POVM.ofOrthonormalBasis (regBasis 2))).op i).comp
    ((Measurement.ofPOVM (POVM.ofOrthonormalBasis xBasis)).op j)‖ ^ 2 = 1 / 2
  rw [basis_measurement_op, basis_measurement_op, rankOne_comp_rankOne,
    norm_smul, norm_rankOne, (regBasis 2).orthonormal.1 i, xBasis.orthonormal.1 j,
    mul_one, mul_one]
  exact z_x_overlap i j

/-- Computational and X measurements are maximally incompatible on a qubit. -/
theorem incompat_z_x : incompat (Measurement.ofPOVM (POVM.ofOrthonormalBasis (regBasis 2)))
    (Measurement.ofPOVM (POVM.ofOrthonormalBasis xBasis)) = 1 / 2 := by
  unfold incompat
  change (⨆ i : Fin 2, ⨆ j : Fin 2,
    ‖((Measurement.ofPOVM zPOVM).op i).comp ((Measurement.ofPOVM xPOVM).op j)‖ ^ 2) = _
  simp only [z_x_op_norm, ciSup_const]

/-- Qubit uncertainty with arbitrary finite-dimensional quantum memory (nats). -/
theorem qubit_eur {B : QSystem.{0}} (ρ : State (qudit 2 ⊗ B)) :
    Real.log 2 + ρ.condVonNeumannEntropy ≤
      (measuredCQ (Measurement.ofPOVM zPOVM) ρ).condVonNeumannEntropy +
      (measuredCQ (Measurement.ofPOVM xPOVM) ρ).condVonNeumannEntropy := by
  have h := theorem11_9_5_ofOrthonormalBasis xBasis ρ zPOVM
  have hc : incompat (Measurement.ofPOVM zPOVM) (Measurement.ofPOVM xPOVM) = 1 / 2 :=
    incompat_z_x
  change Real.log (1 / incompat (Measurement.ofPOVM zPOVM) (Measurement.ofPOVM xPOVM)) +
    ρ.condVonNeumannEntropy ≤ _ at h
  rw [hc, show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
  exact h

/-- Coherent information certified by the two complementary measurement entropies. -/
theorem coherentInfo_ge {B : QSystem.{0}} (ρ : State (qudit 2 ⊗ B)) :
    Real.log 2 - (measuredCQ (Measurement.ofPOVM zPOVM) ρ).condVonNeumannEntropy -
      (measuredCQ (Measurement.ofPOVM xPOVM) ρ).condVonNeumannEntropy ≤
      -ρ.condVonNeumannEntropy := by
  linarith [qubit_eur ρ]

/-- An uncertainty sum below `log 2` witnesses entanglement. -/
theorem not_separable_of_eur {B : QSystem.{0}} (ρ : State (qudit 2 ⊗ B))
    (h : (measuredCQ (Measurement.ofPOVM zPOVM) ρ).condVonNeumannEntropy +
      (measuredCQ (Measurement.ofPOVM xPOVM) ρ).condVonNeumannEntropy < Real.log 2) :
    ¬ Wilde.Ch04.IsSeparableState ρ := by
  intro hsep
  have hn := condEntropy_nonneg_of_isSeparableState hsep
  linarith [qubit_eur ρ]

/-- Bob's state conditioned on Alice's outcome; impossible outcomes have zero weight. -/
def conditionalBob (P : POVM (Fin 2) ℂ (qudit 2).space)
    (ρ : State (qudit 2 ⊗ qudit 2)) (a : Fin 2) : State (qudit 2) :=
  if h : ((Measurement.ofPOVM P).onLeft (qudit 2)).bornProb ρ a ≠ 0 then
    (((Measurement.ofPOVM P).onLeft (qudit 2)).postMeasurement ρ a h).reducedRight
  else ρ.reducedRight

/-- The sequential local Born law when both parties measure the POVM `P`. -/
def jointLaw (P : POVM (Fin 2) ℂ (qudit 2).space)
    (ρ : State (qudit 2 ⊗ qudit 2)) (ab : Fin 2 × Fin 2) : ℝ :=
  ((Measurement.ofPOVM P).onLeft (qudit 2)).bornProb ρ ab.1 *
    (Measurement.ofPOVM P).bornProb (conditionalBob P ρ ab.1) ab.2

/-- Total probability that the two local measurement outcomes disagree. -/
def errorRate (P : POVM (Fin 2) ℂ (qudit 2).space)
    (ρ : State (qudit 2 ⊗ qudit 2)) : ℝ :=
  ∑ ab : Fin 2 × Fin 2, if ab.1 ≠ ab.2 then jointLaw P ρ ab else 0

theorem jointLaw_sum (P : POVM (Fin 2) ℂ (qudit 2).space)
    (ρ : State (qudit 2 ⊗ qudit 2)) : ∑ ab, jointLaw P ρ ab = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [jointLaw, ← Finset.mul_sum, Measurement.sum_bornProb_eq_one, mul_one]
  exact Measurement.sum_bornProb_eq_one _ _

theorem errorRate_eq_errProb (P : POVM (Fin 2) ℂ (qudit 2).space)
    (ρ : State (qudit 2 ⊗ qudit 2)) :
    errorRate P ρ = Wilde.errProb (jointLaw P ρ) id := by
  have hsum := jointLaw_sum P ρ
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum
  simp only [errorRate, Wilde.errProb, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num at *
  linarith

/-- Holevo plus classical Fano bounds the uncertainty of a binary cq ensemble. -/
theorem cq_condEntropy_le_binEntropy {B : QSystem}
    (p : Fin 2 → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (τ : Fin 2 → State B) (m : Measurement (Fin 2) B) :
    (State.mix p hp hsum (fun x => (quditBasis x).toState.tmul (τ x))).condVonNeumannEntropy
      ≤ Real.binEntropy (Wilde.errProb
        (fun xy : Fin 2 × Fin 2 => p xy.1 * m.bornProb (τ xy.1) xy.2) id) := by
  classical
  let q : Fin 2 × Fin 2 → ℝ := fun xy => p xy.1 * m.bornProb (τ xy.1) xy.2
  have hq : ∀ xy, 0 ≤ q xy := fun xy =>
    mul_nonneg (hp xy.1) (m.bornProb_nonneg (τ xy.1) xy.2)
  have hfst : Real.marginalFst q = p := by
    funext x
    simp only [Real.marginalFst, q]
    rw [← Finset.mul_sum, m.sum_bornProb_eq_one, mul_one]
  have hqsum : ∑ xy, q xy = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ x, (∑ y, q (x, y)) = p x from fun x => congrFun hfst x]
    exact hsum
  have hχ := holevoBound_of_chi_monotone p hp hsum τ m
  have hCE :
      (State.mix p hp hsum (fun x => (quditBasis x).toState.tmul (τ x))).condVonNeumannEntropy
        = Real.entropy p - State.holevoChi p hp hsum τ := by
    rw [State.condVonNeumannEntropy_def,
      State.vonNeumannEntropy_jointEntropyTheorem p hp hsum (fun x => quditBasis x)
        (quditBasis_orthonormal 2) τ,
      State.reducedRight_mix]
    simp only [State.reducedRight_tmul]
    rw [State.holevoChi_def]
    ring
  have hclass : Wilde.condEntropy q = Real.entropy p - Real.mutualInfo q := by
    rw [Wilde.condEntropy_eq_sub q hq, Real.mutualInfo_eq, hfst]
    change Real.entropy q - Real.entropy (Real.marginalSnd q) = _
    ring
  have hfano : Wilde.condEntropy q ≤ Real.binEntropy (Wilde.errProb q id) := by
    simpa using Wilde.fano q hq hqsum (id : Fin 2 → Fin 2)
  rw [hCE]
  have hle : Real.entropy p - State.holevoChi p hp hsum τ ≤ Wilde.condEntropy q := by
    rw [hclass]
    exact sub_le_sub_left hχ _
  exact hle.trans hfano

/-- Quantum memory gives at least as much information as Bob's local measurement. -/
theorem measured_condEntropy_le_binEntropy
    (P : POVM (Fin 2) ℂ (qudit 2).space) (ρ : State (qudit 2 ⊗ qudit 2)) :
    (measuredCQ (Measurement.ofPOVM P) ρ).condVonNeumannEntropy ≤
      Real.binEntropy (errorRate P ρ) := by
  rw [errorRate_eq_errProb]
  exact cq_condEntropy_le_binEntropy
    (fun a => ((Measurement.ofPOVM P).onLeft (qudit 2)).bornProb ρ a)
    (fun _ => Measurement.bornProb_nonneg _ _ _) (Measurement.sum_bornProb_eq_one _ _)
    (conditionalBob P ρ) (Measurement.ofPOVM P)

/-- BB84 coherent-information lower bound from the two actual disagreement probabilities. -/
theorem bb84_bound (ρ : State (qudit 2 ⊗ qudit 2)) :
    Real.log 2 - Real.binEntropy (errorRate zPOVM ρ) - Real.binEntropy (errorRate xPOVM ρ) ≤
      -ρ.condVonNeumannEntropy := by
  have hZ := measured_condEntropy_le_binEntropy zPOVM ρ
  have hX := measured_condEntropy_le_binEntropy xPOVM ρ
  linarith [coherentInfo_ge ρ]

/-- BB84 lower bound on Alice's conditional entropy for every purifying Eve. -/
theorem bb84_eve_bound {E : QSystem.{0}} (ψ : PureState (qudit 2 ⊗ (qudit 2 ⊗ E))) :
    Real.log 2 -
      Real.binEntropy (errorRate zPOVM
        ((ψ.toState.congr (QSystem.assoc (qudit 2) (qudit 2) E)).reducedLeft)) -
      Real.binEntropy (errorRate xPOVM
        ((ψ.toState.congr (QSystem.assoc (qudit 2) (qudit 2) E)).reducedLeft)) ≤
      ((ψ.toState.congr
        (QSystem.Iso.leftComm (qudit 2) (qudit 2) E)).reducedRight).condVonNeumannEntropy := by
  rw [← condEntropy_duality ψ]
  exact bb84_bound _

/-- An error-entropy sum below `log 2` witnesses entanglement of the original qubits. -/
theorem entangled_of_errors (ρ : State (qudit 2 ⊗ qudit 2))
    (h : Real.binEntropy (errorRate zPOVM ρ) + Real.binEntropy (errorRate xPOVM ρ) < Real.log 2) :
    ¬ Wilde.Ch04.IsSeparableState ρ := by
  apply not_separable_of_eur ρ
  have hZ := measured_condEntropy_le_binEntropy zPOVM ρ
  have hX := measured_condEntropy_le_binEntropy xPOVM ρ
  linarith

/-- An explicit logarithmic certificate at ten percent error. -/
theorem binEntropy_tenth_lt : 2 * Real.binEntropy (1 / 10) < Real.log 2 := by
  have hlog10 : Real.log 10 ≤ 3 * Real.log 2 + 1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    have hsplit : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (5 / 4) := by
      calc
        Real.log (10 : ℝ) = Real.log ((2 : ℝ)^3 * (5 / 4)) := by norm_num
        _ = Real.log ((2 : ℝ)^3) + Real.log (5 / 4) := by
          rw [Real.log_mul (by norm_num) (by norm_num)]
        _ = 3 * Real.log 2 + Real.log (5 / 4) := by rw [Real.log_pow]; norm_num
    rw [hsplit]
    linarith
  have hlog109 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
  have hbin : Real.binEntropy (1 / 10) ≤ (3 / 10) * Real.log 2 + 1 / 8 := by
    unfold Real.binEntropy
    norm_num at *
    linarith
  have htwo := Real.log_two_gt_d9
  linarith

/-- Binary entropy is bounded by its ten-percent value below that error rate. -/
theorem binEntropy_le_tenth_of_le (q : ℝ) (hq : q ≤ 1 / 10) :
    Real.binEntropy q ≤ Real.binEntropy (1 / 10) := by
  by_cases hq0 : 0 ≤ q
  · exact Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hq0, by linarith⟩ (by norm_num) hq
  · exact (Real.binEntropy_nonpos_of_nonpos (le_of_not_ge hq0)).trans
      (Real.binEntropy_nonneg (by norm_num) (by norm_num))

/-- Error rates of at most ten percent in both bases leave a positive BB84 entropy margin. -/
theorem bb84_positive {qZ qX : ℝ}
    (hZ : qZ ≤ 1 / 10) (hX : qX ≤ 1 / 10) :
    0 < Real.log 2 - Real.binEntropy qZ - Real.binEntropy qX := by
  linarith [binEntropy_le_tenth_of_le qZ hZ,
    binEntropy_le_tenth_of_le qX hX, binEntropy_tenth_lt]

/-- **Headline (entanglement-based BB84 setting).** If the Z- and X-basis disagreement probabilities
of the two-qubit state shared by Alice and Bob are each at most 10%, then for every finite-dimensional
purifying system `E` the quantum conditional entropy `H(A|E)` of Alice's (unmeasured) qubit is strictly
positive, and the shared state is entangled. This is an entropy and entanglement statement only: no
classical-key secrecy, key rate, or protocol-security claim is made (the hashing / Devetak--Winter
achievability theorem is not formalized here). -/
theorem bb84_entangled_and_condEntropy_pos {E : QSystem.{0}}
    (ψ : PureState (qudit 2 ⊗ (qudit 2 ⊗ E)))
    (hZ : errorRate zPOVM
      ((ψ.toState.congr (QSystem.assoc (qudit 2) (qudit 2) E)).reducedLeft) ≤ 1 / 10)
    (hX : errorRate xPOVM
      ((ψ.toState.congr (QSystem.assoc (qudit 2) (qudit 2) E)).reducedLeft) ≤ 1 / 10) :
    0 < ((ψ.toState.congr
        (QSystem.Iso.leftComm (qudit 2) (qudit 2) E)).reducedRight).condVonNeumannEntropy ∧
      ¬ Wilde.Ch04.IsSeparableState
        ((ψ.toState.congr (QSystem.assoc (qudit 2) (qudit 2) E)).reducedLeft) := by
  have hpos := bb84_positive hZ hX
  refine ⟨lt_of_lt_of_le hpos (bb84_eve_bound ψ), ?_⟩
  apply entangled_of_errors
  linarith

end Wilde.Applications.BB84EUR
