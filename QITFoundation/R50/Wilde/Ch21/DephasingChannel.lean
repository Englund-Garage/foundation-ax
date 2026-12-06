/- Port of the supplied upstream-Wilde Apache-2.0 source. Wilde §21.6. -/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import AxQM.Postulates.API.Qubit
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.QA.Postulates.API.Teleportation
import QITFoundation.R50.QA.Postulates.Evolution

namespace Wilde.Ch21
open AxQM ContinuousLinearMap

/-- The qubit dephasing channel of Wilde §21.6. -/
noncomputable def qubitDephasingChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : State qubit) : State qubit where
  op := ((1 - p / 2 : ℝ) : ℂ) • ρ.op + ((p / 2 : ℝ) : ℂ) • (pauliZGate.evolve ρ).op
  isDensity := by
    constructor
    · exact (ρ.isDensity.isPositive.smul_of_nonneg (by exact_mod_cast (by linarith : (0:ℝ) ≤ 1-p/2))).add
        ((pauliZGate.evolve ρ).isDensity.isPositive.smul_of_nonneg
          (by exact_mod_cast (by linarith : (0:ℝ) ≤ p/2)))
    · simp only [toLinearMap_add, toLinearMap_smul, map_add, map_smul,
        ρ.isDensity.trace_eq_one, (pauliZGate.evolve ρ).isDensity.trace_eq_one, smul_eq_mul, mul_one]
      push_cast
      ring

/-- Operator formula for dephasing. -/
@[simp] theorem qubitDephasingChannel_op (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : State qubit) :
    (qubitDephasingChannel p hp0 hp1 ρ).op =
      ((1 - p / 2 : ℝ) : ℂ) • ρ.op + ((p / 2 : ℝ) : ℂ) • (pauliZGate.evolve ρ).op := rfl

/-- The identity and Pauli-Z Kraus operators with square-root weights. -/
noncomputable def dephKraus (p : ℝ) : Fin 2 → (qubit.space →L[ℂ] qubit.space) :=
  ![((Real.sqrt (1 - p / 2) : ℝ) : ℂ) • (1 : qubit.space →L[ℂ] qubit.space),
    ((Real.sqrt (p / 2) : ℝ) : ℂ) • pauliZGate.op]

/-- The two Kraus operators satisfy completeness. -/
theorem dephKraus_completeness (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i, (adjoint (dephKraus p i)).comp (dephKraus p i) = 1 := by
  have h1 : (0:ℝ) ≤ 1 - p / 2 := by linarith
  have h2 : (0:ℝ) ≤ p / 2 := by linarith
  have hs1 := Real.mul_self_sqrt h1
  have hs2 := Real.mul_self_sqrt h2
  have hone : adjoint (1 : qubit.space →L[ℂ] qubit.space) = 1 := by
    rw [← star_eq_adjoint]; exact star_one _
  have hz : (adjoint pauliZGate.op).comp pauliZGate.op = 1 := pauliZGate.adjoint_comp_self
  have e0 : (adjoint (dephKraus p 0)).comp (dephKraus p 0) = ((1 - p/2 : ℝ) : ℂ) • 1 := by
    change (adjoint (((Real.sqrt (1-p/2) : ℝ) : ℂ) • (1 : qubit.space →L[ℂ] qubit.space))).comp
      (((Real.sqrt (1-p/2) : ℝ) : ℂ) • (1 : qubit.space →L[ℂ] qubit.space)) = _
    rw [map_smulₛₗ, smul_comp, comp_smul, hone, smul_smul]
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, hs1]
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have e1 : (adjoint (dephKraus p 1)).comp (dephKraus p 1) = ((p/2 : ℝ) : ℂ) • 1 := by
    change (adjoint (((Real.sqrt (p/2) : ℝ) : ℂ) • pauliZGate.op)).comp
      (((Real.sqrt (p/2) : ℝ) : ℂ) • pauliZGate.op) = _
    rw [map_smulₛₗ, smul_comp, comp_smul, hz, smul_smul]
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, hs2]
  rw [Fin.sum_univ_two, e0, e1, ← add_smul]
  norm_num

/-- Dephasing is completely positive and trace preserving. -/
theorem qubitDephasingChannel_isChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsChannel (qubitDephasingChannel p hp0 hp1) := by
  have h1 : (0:ℝ) ≤ 1 - p / 2 := by linarith
  have h2 : (0:ℝ) ≤ p / 2 := by linarith
  have hs1 := Real.mul_self_sqrt h1
  have hs2 := Real.mul_self_sqrt h2
  have hone : adjoint (1 : qubit.space →L[ℂ] qubit.space) = 1 := by
    rw [← star_eq_adjoint]; exact star_one _
  refine isChannel_of_kraus (dephKraus p) (dephKraus_completeness p hp0 hp1) (fun ρ => ?_)
  rw [qubitDephasingChannel_op, krausSumₗ_apply, Fin.sum_univ_two]
  change _ = ((((Real.sqrt (1-p/2) : ℝ) : ℂ) • (1 : qubit.space →L[ℂ] qubit.space)).comp
    (ρ.op.comp (adjoint (((Real.sqrt (1-p/2) : ℝ) : ℂ) • (1 : qubit.space →L[ℂ] qubit.space)))))
    + ((((Real.sqrt (p/2) : ℝ) : ℂ) • pauliZGate.op).comp
    (ρ.op.comp (adjoint (((Real.sqrt (p/2) : ℝ) : ℂ) • pauliZGate.op))))
  rw [map_smulₛₗ, map_smulₛₗ, hone]
  simp only [Complex.conj_ofReal, smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul, hs1, hs2,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rfl
end Wilde.Ch21
