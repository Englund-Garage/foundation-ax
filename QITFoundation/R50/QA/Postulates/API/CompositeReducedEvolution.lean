import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.CompositeStateEvolution
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import AxQM.Postulates.API.ReducedStateComm
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.SystemIsoComm
import AxQM.Postulates.API.Associator
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.API.CompositeReducedEvolution

/-!
# Reduced states after a local evolution

A product unitary on a composite system acts on the marginals factorwise: the unitary on the kept
factor conjugates the reduced state, and the unitary on the traced-out factor disappears with it,
`Tr_T ((U ⊗ V) ρ (U ⊗ V)†) = U (Tr_T ρ) U†` and `Tr_S ((U ⊗ V) ρ (U ⊗ V)†) = V (Tr_S ρ) V†`
(Nielsen & Chuang §2.4.3 with §2.1.7 eq. (2.45); Wilde §4.3.3: the partial trace over a system is
invariant under a unitary acting on that system).

`Evolution.congr` of `QITFoundation.Postulates.SystemIso` takes the evolution first and the
isomorphism second, so the original `Evolution.congr e U` is written `U.congr e` here. The
docstrings below keep the original references; in this module the partial-trace passes are the
private helpers `partialTraceRight_map_id_conj` (a map on the kept factor) and
`partialTraceRight_id_map_conj_unitary` (a unitary on the traced-out factor), and the original's
`State.reducedLeft_evolve_tmul` is the private `reducedLeft_evolve_tmul_aux`.
-/

open scoped InnerProductSpace TensorProduct
open ContinuousLinearMap

noncomputable section

namespace AxQM

section PartialTraceConj

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Maps on the kept factor pass through the partial trace over the other factor:
`Tr_F ((A ⊗ I) f (B ⊗ I)) = A (Tr_F f) B` (Wilde §4.3.3). -/
private theorem partialTraceRight_map_id_conj (b : OrthonormalBasis ι 𝕜 F) (A B : E →ₗ[𝕜] E)
    (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    LinearMap.partialTraceRight b
        (TensorProduct.map A LinearMap.id ∘ₗ f ∘ₗ TensorProduct.map B LinearMap.id) =
      A ∘ₗ LinearMap.partialTraceRight b f ∘ₗ B := by
  ext x
  simp only [LinearMap.partialTraceRight_apply_rid, LinearMap.comp_apply, map_sum,
    TensorProduct.map_tmul, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize f (B x ⊗ₜ b j) = y
  induction y using TensorProduct.inductionOn with
  | tmul u v => simp
  | add y z hy hz => simp only [map_add, hy, hz]

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] [CompleteSpace F]

/-- The partial trace over `F` is invariant under a unitary on `F`:
`Tr_F ((I ⊗ V) f (I ⊗ V†)) = Tr_F f` (Wilde §4.3.3). Computing the left side in the basis `b`
is computing the right side in the rotated orthonormal basis `V† b`. -/
private theorem partialTraceRight_id_map_conj_unitary (b : OrthonormalBasis ι 𝕜 F)
    (V : F →L[𝕜] F) (hV : V ∈ unitary (F →L[𝕜] F)) (f : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    LinearMap.partialTraceRight b (TensorProduct.map LinearMap.id (V : F →ₗ[𝕜] F) ∘ₗ f ∘ₗ
        TensorProduct.map LinearMap.id (adjoint V : F →ₗ[𝕜] F)) =
      LinearMap.partialTraceRight b f := by
  set W : F ≃ₗᵢ[𝕜] F := Unitary.linearIsometryEquiv ⟨V, hV⟩
  have hW : ∀ y, W.symm y = adjoint V y := fun y => by
    rw [← star_eq_adjoint]; rfl
  rw [LinearMap.partialTraceRight_congr_basis b (b.map W.symm) f]
  ext x
  simp only [LinearMap.partialTraceRight_apply_rid, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, OrthonormalBasis.map_apply, hW, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize f (x ⊗ₜ adjoint V (b j)) = y
  induction y using TensorProduct.inductionOn with
  | tmul u v => simp [ContinuousLinearMap.adjoint_inner_left]
  | add y z hy hz => simp only [map_add, hy, hz]

end PartialTraceConj

variable {S T : QSystem}

/-- The left marginal is unchanged by a unitary on the traced-out right factor:
`Tr_T ((I ⊗ V) ρ (I ⊗ V)†) = Tr_T ρ` (Wilde §4.3.3). -/
private theorem reducedLeft_evolve_id_tmul_aux (V : Evolution T) (ρ : State (S ⊗ T)) :
    (((Evolution.id (S := S)).tmul V).evolve ρ).reducedLeft = ρ.reducedLeft := by
  ext1
  let f : S.space ⊗[ℂ] T.space →L[ℂ] S.space ⊗[ℂ] T.space := ρ.op
  change (LinearMap.partialTraceRight (stdOrthonormalBasis ℂ T.space)
      ((TensorProduct.mapL (1 : S.space →L[ℂ] S.space) V.op ∘L
        (f ∘L adjoint (TensorProduct.mapL (1 : S.space →L[ℂ] S.space) V.op)) :
          S.space ⊗[ℂ] T.space →L[ℂ] S.space ⊗[ℂ] T.space) :
        S.space ⊗[ℂ] T.space →ₗ[ℂ] S.space ⊗[ℂ] T.space)).toContinuousLinearMap =
    (LinearMap.partialTraceRight (stdOrthonormalBasis ℂ T.space)
      (f : S.space ⊗[ℂ] T.space →ₗ[ℂ] S.space ⊗[ℂ] T.space)).toContinuousLinearMap
  rw [TensorProduct.adjoint_mapL, adjoint_one, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, TensorProduct.toLinearMap_mapL,
    TensorProduct.toLinearMap_mapL,
    ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id,
    partialTraceRight_id_map_conj_unitary _ V.op V.unitary]

/-- The left marginal after a product unitary `U ⊗ V` is `U ρ_S U†`: factor
`U ⊗ V = (U ⊗ I)(I ⊗ V)`, drop `I ⊗ V` (`reducedLeft_evolve_id_tmul_aux`) and apply
`State.reducedLeft_evolve_tmul_id`. -/
private theorem reducedLeft_evolve_tmul_aux (U : Evolution S) (V : Evolution T)
    (ρ : State (S ⊗ T)) :
    ((U.tmul V).evolve ρ).reducedLeft = U.evolve ρ.reducedLeft := by
  have hUV : U.tmul V = (U.tmul (Evolution.id (S := T))).comp ((Evolution.id (S := S)).tmul V) := by
    apply Evolution.ext
    change TensorProduct.mapL U.op V.op =
      TensorProduct.mapL U.op (1 : T.space →L[ℂ] T.space) ∘L
        TensorProduct.mapL (1 : S.space →L[ℂ] S.space) V.op
    rw [← TensorProduct.mapL_comp]
    rfl
  rw [hUV, Evolution.evolve_comp, State.reducedLeft_evolve_tmul_id,
    reducedLeft_evolve_id_tmul_aux]

end AxQM
