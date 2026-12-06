import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import AxQM.Postulates.API.SubadditivityReformulations
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.API.LeftCommMarginal

/-!
# The left-commutation marginal law

For a tripartite state on `X ⊗ (Y ⊗ Z)`, bringing the middle factor `Y` to the front with
`QSystem.Iso.leftComm` and tracing out `X ⊗ Z` gives the middle marginal, which is also obtained by
tracing out `X` and then `Z` (Wilde §4.3.3, Definition 4.3.4; Nielsen & Chuang §2.4.3: partial
traces over disjoint factors compose).

`State.congr` takes the state first in `QITFoundation`, so `State.congr e ρ` is written `ρ.congr e`.
-/

open scoped InnerProductSpace TensorProduct
noncomputable section
namespace AxQM
variable {X Y Z : QSystem}

namespace R50Aux

/-- The inverse left-commutation reshape on a pure triple tensor:
`(leftComm X Y Z)⁻¹ (y ⊗ (x ⊗ z)) = x ⊗ (y ⊗ z)`. -/
theorem leftComm_symm_toIsometry_tmul_tmul (x : X.space) (y : Y.space) (z : Z.space) :
    (QSystem.Iso.leftComm X Y Z).toIsometry.symm (y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] z)) =
      x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) := by
  -- the forward reshape `x ⊗ (y ⊗ z) ↦ y ⊗ (x ⊗ z)` holds by unfolding on pure tensors
  exact (LinearIsometryEquiv.symm_apply_eq _).mpr rfl

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Tracing out `E ⊗ G` after a left-commutation `L : E ⊗ (F ⊗ G) ≃ F ⊗ (E ⊗ G)` is tracing out `E`
and then `G`: `Tr_{EG} (L f L⁻¹) = Tr_G (Tr_E f)`, in any orthonormal bases. -/
theorem partialTraceRight_conj_leftComm {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]
    (b : OrthonormalBasis ι ℂ (E ⊗[ℂ] G)) (a : OrthonormalBasis ι₁ ℂ E)
    (c : OrthonormalBasis ι₂ ℂ G) (L : E ⊗[ℂ] (F ⊗[ℂ] G) ≃ₗᵢ[ℂ] F ⊗[ℂ] (E ⊗[ℂ] G))
    (hL : ∀ (u : E) (v : F) (w : G), L.symm (v ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] w)) = u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))
    (f : E ⊗[ℂ] (F ⊗[ℂ] G) →L[ℂ] E ⊗[ℂ] (F ⊗[ℂ] G)) :
    LinearMap.partialTraceRight b
        (LinearIsometryEquiv.conjStarAlgEquiv (𝕜 := ℂ) (H := E ⊗[ℂ] (F ⊗[ℂ] G))
          (K := F ⊗[ℂ] (E ⊗[ℂ] G)) L f).toLinearMap =
      LinearMap.partialTraceRight c (LinearMap.partialTraceLeft a f.toLinearMap) := by
  -- trace out `E ⊗ G` in the product basis `aᵢ ⊗ cₖ` instead
  rw [LinearMap.partialTraceRight_congr_basis b (a.tensorProduct c)]
  ext x
  apply ext_inner_left ℂ
  intro y
  simp only [LinearMap.partialTraceLeft_eq_sum_adjoint,
    LinearMap.partialTraceRight_eq_sum_adjoint, LinearMap.sum_apply, inner_sum,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right, TensorProduct.mk_apply,
    LinearMap.flip_apply, Fintype.sum_prod_type, OrthonormalBasis.tensorProduct_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  -- move `L` across the inner product and undo it on both pure tensors
  rw [ContinuousLinearMap.coe_coe, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hL]
  have h2 : L (a i ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] c k)) = y ⊗ₜ[ℂ] (a i ⊗ₜ[ℂ] c k) := by
    rw [← L.apply_symm_apply (y ⊗ₜ[ℂ] (a i ⊗ₜ[ℂ] c k)), hL]
  have h3 := LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := E ⊗[ℂ] (F ⊗[ℂ] G))
    (E' := F ⊗[ℂ] (E ⊗[ℂ] G)) L (a i ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] c k)) (f (a i ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] c k)))
  rw [h2] at h3
  exact h3

end R50Aux

end AxQM
