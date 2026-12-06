import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.ReducedStateTransport

/-!
# Transport of states and reduced states

Functoriality of the transport `State.congr` along system isomorphisms (`congr_trans`,
`congr_refl`), and invariance of the left marginal under a unitary reshaping of the traced-out
right factor (Wilde §4.3.3 and §4.6.3; Nielsen & Chuang §2.4.3).
-/

open scoped InnerProductSpace TensorProduct
noncomputable section
namespace AxQM
variable {S T : QSystem}

namespace R50Aux

variable {E F F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ F'] in
/-- Contracting the right factor against `u c` after applying `id ⊗ u` is contracting against `c`:
`(I ⊗ ⟨u c|) ∘ (I ⊗ u) = I ⊗ ⟨c|`, since `u` preserves inner products. -/
theorem lTensor_inner_comp_tmul_refl (u : F ≃ₗᵢ[ℂ] F') (c : F) :
    (innerₛₗ ℂ (u c)).lTensor E ∘ₗ
        (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E) u).toLinearEquiv.toLinearMap =
      (innerₛₗ ℂ c).lTensor E := by
  apply TensorProduct.ext'
  intro x y
  simp [LinearIsometryEquiv.inner_map_map]

/-- The partial trace over the right factor is invariant under conjugating by `id ⊗ u` for an
isometric isomorphism `u : F ≃ₗᵢ F'` of the traced-out factor, in any orthonormal bases:
`Tr_{F'} ((I ⊗ u) f (I ⊗ u)⁻¹) = Tr_F f`. -/
theorem partialTraceRight_conj_tmul_refl {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℂ F') (b' : OrthonormalBasis ι' ℂ F) (u : F ≃ₗᵢ[ℂ] F')
    (f : E ⊗[ℂ] F →L[ℂ] E ⊗[ℂ] F) :
    LinearMap.partialTraceRight b
        (((TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E) u).conjStarAlgEquiv f :
          E ⊗[ℂ] F' →L[ℂ] E ⊗[ℂ] F') : E ⊗[ℂ] F' →ₗ[ℂ] E ⊗[ℂ] F') =
      LinearMap.partialTraceRight b' (f : E ⊗[ℂ] F →ₗ[ℂ] E ⊗[ℂ] F) := by
  -- trace out `F'` in the transported basis `u b'` instead
  rw [LinearMap.partialTraceRight_congr_basis b (b'.map u)]
  ext x
  rw [LinearMap.partialTraceRight_apply_rid, LinearMap.partialTraceRight_apply_rid]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpre : (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ E) u).symm
      (x ⊗ₜ[ℂ] u (b' j)) = x ⊗ₜ[ℂ] b' j := by
    rw [TensorProduct.congrIsometry_symm, TensorProduct.congrIsometry_apply]
    simp [TensorProduct.congr_tmul]
  have hcontr := congrArg (fun L => L (f (x ⊗ₜ[ℂ] b' j)))
    (lTensor_inner_comp_tmul_refl (E := E) u (b' j))
  simp only [LinearMap.comp_apply] at hcontr
  simp only [ContinuousLinearMap.coe_coe, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hpre,
    OrthonormalBasis.map_apply]
  rw [← hcontr]
  rfl

end R50Aux

end AxQM
