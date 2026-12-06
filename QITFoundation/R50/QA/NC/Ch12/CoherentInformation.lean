import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import AxQM.NC.Ch11.Theorem11_15
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.NC.Ch11.TriangleInequality
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
import AxQM.Postulates.API.Ensemble
import QITFoundation.Mathlib.Eigenbasis
import QITFoundation.R50.QA.Postulates.API.PureMarginalEntropy
import AxQM.Postulates.API.ReducedStateComm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.ReferencePurification
import AxQM.Postulates.API.SubadditivityReformulations
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.PartialTraceReassoc
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.Wilde.Core.PartialTraceCyclic
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.NC.Ch12.CoherentInformation

open scoped InnerProductSpace TensorProduct
noncomputable section
namespace AxQM
variable {A B C Q : QSystem}

namespace CoherentInformationAux
set_option backward.isDefEq.respectTransparency false in
/-- A local unitary acts on the untraced marginal by conjugation. -/
theorem right_evolve (ρ : State (A ⊗ B)) (U : Evolution B) :
    (((Evolution.id (S := A)).tmul U).evolve ρ).reducedRight =
      U.evolve ρ.reducedRight := by
  apply State.ext
  let f : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space := ρ.op
  change (LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space)
      ((TensorProduct.mapL (1 : A.space →L[ℂ] A.space) U.op).comp
        (f.comp (ContinuousLinearMap.adjoint
          (TensorProduct.mapL (1 : A.space →L[ℂ] A.space) U.op)))).toLinearMap).toContinuousLinearMap =
    U.op.comp ((LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space)
      f.toLinearMap).toContinuousLinearMap.comp (ContinuousLinearMap.adjoint U.op))
  rw [TensorProduct.mapL_adjoint, ContinuousLinearMap.adjoint_one]
  apply ContinuousLinearMap.coe_injective
  simp only [LinearMap.coe_toContinuousLinearMap, ContinuousLinearMap.toLinearMap_comp,
    TensorProduct.toLinearMap_mapL, ContinuousLinearMap.toLinearMap_one,
    Module.End.one_eq_id]
  change LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space)
      ((TensorProduct.map LinearMap.id U.op.toLinearMap) ∘ₗ f.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (ContinuousLinearMap.adjoint U.op).toLinearMap) = _
  rw [← LinearMap.comp_assoc, LinearMap.partialTraceLeft_comp_tensorMap_id,
    LinearMap.partialTraceLeft_tensorMap_id_comp]
  rfl

/-- Adjoining an ancilla and reassociating extends the right marginal by that ancilla. -/
theorem right_ancilla (ρ : State (A ⊗ B)) (τ : State C) :
    ((ρ.tmul τ).congr (QSystem.assoc A B C).symm).reducedRight =
      ρ.reducedRight.tmul τ := by
  ext1
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext'
  intro b c
  apply TensorProduct.ext_iff_inner_left.mpr
  intro b' c'
  let f : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space := ρ.op
  change ⟪b' ⊗ₜ[ℂ] c', LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space)
    ((TensorProduct.assocIsometry ℂ A.space B.space C.space).conjStarAlgEquiv
      (TensorProduct.mapL f τ.op)).toLinearMap (b ⊗ₜ[ℂ] c)⟫_ℂ =
      ⟪b' ⊗ₜ[ℂ] c', TensorProduct.mapL
        (LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space) f.toLinearMap).toContinuousLinearMap
        τ.op (b ⊗ₜ[ℂ] c)⟫_ℂ
  simp only [TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
    ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
    LinearMap.partialTraceLeft_eq_sum_adjoint, LinearMap.sum_apply, inner_sum,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, TensorProduct.mk_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [LinearIsometryEquiv.symm_symm, TensorProduct.assocIsometry_symm_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.mapL_tmul, TensorProduct.inner_tmul] using
    ((TensorProduct.assocIsometry ℂ A.space B.space C.space).symm.inner_map_eq_flip
      ((stdOrthonormalBasis ℂ A.space) i ⊗ₜ[ℂ] (b' ⊗ₜ[ℂ] c'))
      ((TensorProduct.mapL f τ.op)
        ((TensorProduct.assocIsometry ℂ A.space B.space C.space).symm
          ((stdOrthonormalBasis ℂ A.space) i ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))))).symm
/-- Discarding the two right factors is independent of bracketing. -/
theorem left_assoc (ρ : State (A ⊗ (B ⊗ C))) :
    ((ρ.congr (QSystem.assoc A B C)).reducedLeft).reducedLeft = ρ.reducedLeft := by
  ext1
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  let bB := stdOrthonormalBasis ℂ B.space
  let bC := stdOrthonormalBasis ℂ C.space
  let f : A.space ⊗[ℂ] (B.space ⊗[ℂ] C.space) →L[ℂ]
      A.space ⊗[ℂ] (B.space ⊗[ℂ] C.space) := ρ.op
  change ⟪y, LinearMap.partialTraceRight bB (LinearMap.partialTraceRight bC
      ((TensorProduct.assocIsometry ℂ A.space B.space C.space).symm.conjStarAlgEquiv f).toLinearMap) x⟫_ℂ =
    ⟪y, LinearMap.partialTraceRight (stdOrthonormalBasis ℂ (B.space ⊗[ℂ] C.space)) f.toLinearMap x⟫_ℂ
  rw [LinearMap.partialTraceRight_congr_basis (stdOrthonormalBasis ℂ (B.space ⊗[ℂ] C.space))
    (bB.tensorProduct bC)]
  simp only [LinearMap.partialTraceRight_eq_sum_adjoint, LinearMap.sum_apply, inner_sum,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, TensorProduct.mk_apply,
    LinearMap.flip_apply, Fintype.sum_prod_type, OrthonormalBasis.tensorProduct_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ⟪y ⊗ₜ[ℂ] bB i ⊗ₜ[ℂ] bC j,
    (TensorProduct.assocIsometry ℂ A.space B.space C.space).symm
      (f ((TensorProduct.assocIsometry ℂ A.space B.space C.space)
        (x ⊗ₜ[ℂ] bB i ⊗ₜ[ℂ] bC j)))⟫_ℂ = _
  rw [← (TensorProduct.assocIsometry ℂ A.space B.space C.space).inner_map_eq_flip]
  simp only [TensorProduct.assocIsometry_apply, TensorProduct.assoc_tmul]
  rfl
/-- Cyclicity of the partial trace on the discarded factor. -/
theorem trace_right_cycle {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ F)
    (S : F →ₗ[ℂ] F) (T : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) :
    LinearMap.partialTraceRight b (T ∘ₗ TensorProduct.map LinearMap.id S) =
      LinearMap.partialTraceRight b (TensorProduct.map LinearMap.id S ∘ₗ T) := by
  open LinearMap in
    refine sub_eq_zero.mp <| eq_zero_of_trace_adjoint_comp_self_eq_zero _ ?_
    set Δ := partialTraceRight b (T ∘ₗ TensorProduct.map LinearMap.id S)
      - partialTraceRight b (TensorProduct.map LinearMap.id S ∘ₗ T) with hΔ
    rw [hΔ, LinearMap.comp_sub, map_sub, sub_eq_zero,
      (trace_tensorMap_id_comp_eq_trace_comp_partialTraceRight b Δ.adjoint _).symm,
      (trace_tensorMap_id_comp_eq_trace_comp_partialTraceRight b Δ.adjoint _).symm]
    rw [← LinearMap.comp_assoc, trace_comp_comm', ← LinearMap.comp_assoc,
      ← tensorMap_id_comp_tensorMap_id_comm, LinearMap.comp_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A unitary on the discarded factor preserves the left marginal. -/
theorem left_evolve (ρ : State (A ⊗ B)) (U : Evolution B) :
    (((Evolution.id (S := A)).tmul U).evolve ρ).reducedLeft = ρ.reducedLeft := by
  apply State.ext
  let f : A.space ⊗[ℂ] B.space →L[ℂ] A.space ⊗[ℂ] B.space := ρ.op
  change (LinearMap.partialTraceRight (stdOrthonormalBasis ℂ B.space)
      ((TensorProduct.mapL (1 : A.space →L[ℂ] A.space) U.op).comp
        (f.comp (ContinuousLinearMap.adjoint
          (TensorProduct.mapL (1 : A.space →L[ℂ] A.space) U.op)))).toLinearMap).toContinuousLinearMap =
    (LinearMap.partialTraceRight (stdOrthonormalBasis ℂ B.space) f.toLinearMap).toContinuousLinearMap
  rw [TensorProduct.mapL_adjoint, ContinuousLinearMap.adjoint_one]
  apply ContinuousLinearMap.coe_injective
  simp only [LinearMap.coe_toContinuousLinearMap, ContinuousLinearMap.toLinearMap_comp,
    TensorProduct.toLinearMap_mapL, ContinuousLinearMap.toLinearMap_one,
    Module.End.one_eq_id]
  change LinearMap.partialTraceRight (stdOrthonormalBasis ℂ B.space)
      ((TensorProduct.map LinearMap.id U.op.toLinearMap) ∘ₗ f.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (ContinuousLinearMap.adjoint U.op).toLinearMap) = _
  rw [← LinearMap.comp_assoc, trace_right_cycle, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
    LinearMap.id_comp]
  have hu : (ContinuousLinearMap.adjoint U.op).toLinearMap ∘ₗ U.op.toLinearMap = LinearMap.id := by
    exact congrArg ContinuousLinearMap.toLinearMap U.adjoint_comp_self
  rw [hu, TensorProduct.map_id, LinearMap.id_comp]

/-- The dilation leaves its reference marginal unchanged. -/
theorem left_channel (ρ : State (A ⊗ B)) (U : Evolution (B ⊗ C)) (ω : PureState C) :
    (ρ.dilatedChannelOnRight U ω).reducedLeft = ρ.reducedLeft := by
  unfold State.dilatedChannelOnRight
  rw [left_assoc, left_evolve]
  have h := left_assoc ((ρ.tmul ω.toState).congr (QSystem.assoc A B C).symm)
  rw [State.congr_congr_symm, State.reducedLeft_tmul] at h
  exact h.symm
end CoherentInformationAux

end AxQM
