import QITFoundation.R50.QA.NC.Ch12.CoherentInformation
import AxQM.Postulates.API.CompositeState
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.QA.Postulates.API.PureMarginalEntropy
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.NC.Ch12.Exercise12_15

open scoped InnerProductSpace TensorProduct
noncomputable section
namespace AxQM
variable {A B C : QSystem}

namespace Exercise12_15Aux
/-- Discarding the left two factors is independent of bracketing. -/
theorem right_assoc (ρ : State (A ⊗ (B ⊗ C))) :
    (ρ.congr (QSystem.assoc A B C)).reducedRight = ρ.reducedRight.reducedRight := by
  ext1
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  let a := stdOrthonormalBasis ℂ A.space
  let b := stdOrthonormalBasis ℂ B.space
  let f : A.space ⊗[ℂ] (B.space ⊗[ℂ] C.space) →L[ℂ]
      A.space ⊗[ℂ] (B.space ⊗[ℂ] C.space) := ρ.op
  change ⟪y, LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ (A.space ⊗[ℂ] B.space))
      ((TensorProduct.assocIsometry ℂ A.space B.space C.space).symm.conjStarAlgEquiv f).toLinearMap x⟫_ℂ =
    ⟪y, LinearMap.partialTraceLeft b (LinearMap.partialTraceLeft a f.toLinearMap) x⟫_ℂ
  rw [LinearMap.partialTraceLeft_congr_basis (stdOrthonormalBasis ℂ (A.space ⊗[ℂ] B.space))
    (a.tensorProduct b)]
  simp only [LinearMap.partialTraceLeft_eq_sum_adjoint, LinearMap.sum_apply, inner_sum,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, TensorProduct.mk_apply,
    Fintype.sum_prod_type, OrthonormalBasis.tensorProduct_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change ⟪a i ⊗ₜ[ℂ] b j ⊗ₜ[ℂ] y,
    (TensorProduct.assocIsometry ℂ A.space B.space C.space).symm
      (f ((TensorProduct.assocIsometry ℂ A.space B.space C.space)
        (a i ⊗ₜ[ℂ] b j ⊗ₜ[ℂ] x)))⟫_ℂ = _
  rw [← (TensorProduct.assocIsometry ℂ A.space B.space C.space).inner_map_eq_flip]
  simp only [TensorProduct.assocIsometry_apply, TensorProduct.assoc_tmul]
  rfl
end Exercise12_15Aux

end AxQM
