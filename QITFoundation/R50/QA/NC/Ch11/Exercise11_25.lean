import QITFoundation.Core
import AxQM.Postulates.API.ArakiLiebEqualityConditions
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
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyMonotone
import AxQM.NC.Ch11.Exercise11_25

open scoped InnerProductSpace TensorProduct ComplexOrder
noncomputable section
namespace AxQM
namespace R50Aux

/-- The entropy gain of mixing equals the average relative entropy to the mixture. -/
theorem entropy_gain_mix {S : QSystem} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (ρ : ι → State S) :
    ∑ i, p i * (ρ i).quantumRelativeEntropy (State.mix p hp hsum ρ) =
      (State.mix p hp hsum ρ).vonNeumannEntropy - ∑ i, p i * (ρ i).vonNeumannEntropy := by
  let σ := State.mix p hp hsum ρ
  have htrace : ∑ i, p i * RCLike.re (LinearMap.trace ℂ S.space
      ((cfc Real.log σ.op).toLinearMap ∘ₗ (ρ i).op.toLinearMap)) =
      -σ.vonNeumannEntropy := by
    have h := σ.isDensity.re_trace_cfc_log_self_eq_neg_vonNeumannEntropy
    change RCLike.re (LinearMap.trace ℂ S.space
      ((cfc Real.log σ.op).toLinearMap ∘ₗ σ.op.toLinearMap)) = _ at h
    have hs : σ.op.toLinearMap = ∑ i, (p i : ℂ) • (ρ i).op.toLinearMap := by
      simp only [σ, State.mix_op, ContinuousLinearMap.toLinearMap_sum,
        ContinuousLinearMap.toLinearMap_smul]
    change RCLike.re (LinearMap.trace ℂ S.space
      ((cfc Real.log σ.op).toLinearMap * σ.op.toLinearMap)) = _ at h
    rw [hs, Finset.mul_sum] at h
    simpa only [mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Module.End.mul_eq_comp, State.vonNeumannEntropy_def] using h
  simp_rw [State.quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub, mul_sub, mul_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, htrace]
  ring

/-- A positively weighted member is supported on the mixture. -/
theorem support_mix {S : QSystem} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (ρ : ι → State S) (i : ι) (hi : 0 < p i) :
    (ρ i).op.HasSupportLE (State.mix p hp hsum ρ).op := by
  classical
  intro x hx
  change (State.mix p hp hsum ρ).op x = 0 at hx
  have hn (j : ι) : 0 ≤ p j * RCLike.re ⟪x, (ρ j).op x⟫_ℂ :=
    mul_nonneg (hp j) ((ρ j).isDensity.isPositive.re_inner_nonneg_right x)
  have hz : ∑ j, p j * RCLike.re ⟪x, (ρ j).op x⟫_ℂ = 0 := by
    have h := congrArg (fun y => RCLike.re ⟪x, y⟫_ℂ) hx
    simpa only [State.mix_op, sum_apply, smul_apply, inner_sum, inner_smul_right,
      map_sum, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      inner_zero_right, map_zero] using h
  have hi0 : p i * RCLike.re ⟪x, (ρ i).op x⟫_ℂ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i (Finset.mem_univ i)
  exact ContinuousLinearMap.apply_eq_zero_of_re_inner_self_eq_zero
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (ρ i).isDensity.isPositive)
    ((mul_eq_zero.mp hi0).resolve_left (ne_of_gt hi))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Discarding the left tensor factor contracts relative entropy on its finite branch. -/
theorem relativeEntropy_reducedRight_le {A B : QSystem} (ρ σ : State (A ⊗ B))
    (h : ρ.op.HasSupportLE σ.op) :
    ρ.reducedRight.quantumRelativeEntropy σ.reducedRight ≤ ρ.quantumRelativeEntropy σ := by
  have := ρ.reducedLeft.isDensity.nontrivial
  let : Nonempty (Fin (Module.finrank ℂ A.space)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let e := TensorProduct.commIsometry ℂ A.space B.space
  have bridge (X : (A ⊗ B).space →L[ℂ] (A ⊗ B).space) :
      (LinearMap.partialTraceRight (stdOrthonormalBasis ℂ A.space)
        (e.conjStarAlgEquiv X).toLinearMap).toContinuousLinearMap =
      (LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space)
        X.toLinearMap).toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    ext x
    apply ext_inner_left ℂ
    intro y
    simp only [LinearMap.coe_toContinuousLinearMap]
    rw [LinearMap.partialTraceRight_eq_sum_adjoint, LinearMap.partialTraceLeft_eq_sum_adjoint]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, inner_sum,
      LinearMap.adjoint_inner_right, LinearMap.flip_apply]
    apply Finset.sum_congr rfl
    intro j _
    change ⟪y ⊗ₜ[ℂ] _, e (X (e.symm (x ⊗ₜ[ℂ] _)))⟫_ℂ = _
    rw [← e.apply_symm_apply (y ⊗ₜ[ℂ] (stdOrthonormalBasis ℂ A.space) j),
      e.inner_map_map]
    simp [e]
    rfl
  have hm := ContinuousLinearMap.quantumRelativeEntropy_partialTraceRight_le_of_hasSupportLE
    (stdOrthonormalBasis ℂ A.space)
    (ρ.isDensity.conjStarAlgEquiv e).isPositive
    (σ.isDensity.conjStarAlgEquiv e).isPositive
    (h.conjStarAlgEquiv e)
  erw [bridge ρ.op, bridge σ.op] at hm
  erw [ContinuousLinearMap.quantumRelativeEntropy_conjStarAlgEquiv_of_isSelfAdjoint e
    ρ.isDensity.isPositive.isSelfAdjoint σ.isDensity.isPositive.isSelfAdjoint] at hm
  exact hm
end R50Aux

end AxQM
