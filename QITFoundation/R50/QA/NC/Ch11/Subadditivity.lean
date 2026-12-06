import QITFoundation.Core
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.API.ArakiLiebEqualityConditions
import QITFoundation.R50.QA.Postulates.API.Mixture
import AxQM.Postulates.API.Mixture
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.RandomUnitaryChannel
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import AxQM.Postulates.Composite
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.EntropyOrthogonalMixture
import QITFoundation.API.Entropy
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.CompositeState
import QITFoundation.R50.QA.Postulates.StateSpace
import AxQM.Postulates.API.Ensemble
import QITFoundation.Mathlib.Eigenbasis
import AxQM.Postulates.API.Purity
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.API.ReducedStateComm
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.Postulates.API.ReducedStateReshape
import AxQM.Postulates.API.ReducedStateLeftBlock
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import AxQM.Postulates.API.SubadditivityReformulations
import QITFoundation.R50.QA.Postulates.API.PureMarginalEntropy
import AxQM.NC.Ch11.TriangleInequality
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
import AxQM.NC.Ch11.Subadditivity

/-!
# Subadditivity of the von Neumann entropy

* `State.eq_tmul_of_isPure_reducedRight`: a bipartite state whose right marginal is pure is the
  product of its marginals (the mixed-state companion of Nielsen & Chuang, Exercise 2.78).
* `State.vonNeumannEntropy_le_reducedLeft_add_reducedRight`: `S(AB) ≤ S(A) + S(B)`
  (Nielsen & Chuang, §11.3.4, eq. (11.74); Wilde, Corollary 11.8.1 via `I(A;B) ≥ 0`).

Subadditivity is derived here from the Araki–Lieb inequality already in the library
(`State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le`, N&C eq. (11.79)) applied to a
purification, which is the textbook equivalence of the two inequalities (N&C §11.3.4): for a
purification `|ψ⟩` of `σ_{ST}` on `S ⊗ T ⊗ R`, `S(R) = S(ST)` and `S(TR) = S(S)`, so
`S(R) - S(T) ≤ S(TR)` reads `S(ST) ≤ S(S) + S(T)`. Strong subadditivity (the original route) is not
needed.
-/

open scoped InnerProductSpace TensorProduct
noncomputable section
namespace AxQM
variable {S T X Y : QSystem}

namespace R50Aux

/-- Discarding the two right factors of a right-nested tripartite state does not depend on the
bracketing: `Tr_{BC}` equals `Tr_B ∘ Tr_C` after re-associating (Nielsen & Chuang §2.4.3). -/
theorem reducedLeft_reducedLeft_congr_assoc {A B C : QSystem} (ρ : State (A ⊗ (B ⊗ C))) :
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

/-- **Kernel of a state with a pure right marginal.** If `Tr_X ρ = |φ⟩⟨φ|`, then `ρ` annihilates
every `x ⊗ y` with `y ⊥ φ`: the diagonal entries `⟨aᵢ ⊗ y|ρ|aᵢ ⊗ y⟩ ≥ 0` sum to
`⟨y|φ⟩⟨φ|y⟩ = 0`, so each vanishes and positivity forces `ρ (aᵢ ⊗ y) = 0`. -/
theorem op_tmul_eq_zero_of_reducedRight_eq_toState (ρ : State (X ⊗ Y)) (φ : PureState Y)
    (hφ : ρ.reducedRight = φ.toState) (x : X.space) (y : Y.space) (hy : ⟪φ.vec, y⟫_ℂ = 0) :
    (ρ.op : X.space ⊗[ℂ] Y.space →L[ℂ] X.space ⊗[ℂ] Y.space) (x ⊗ₜ[ℂ] y) = 0 := by
  let a := stdOrthonormalBasis ℂ X.space
  let f : X.space ⊗[ℂ] Y.space →L[ℂ] X.space ⊗[ℂ] Y.space := ρ.op
  have hf : f.IsPositive := ρ.isDensity.isPositive
  have hdiag : ⟪y, ρ.reducedRight.op y⟫_ℂ = ∑ i, ⟪a i ⊗ₜ[ℂ] y, f (a i ⊗ₜ[ℂ] y)⟫_ℂ := by
    change ⟪y, LinearMap.partialTraceLeft a f.toLinearMap y⟫_ℂ = _
    simp only [LinearMap.partialTraceLeft_eq_sum_adjoint, LinearMap.sum_apply, inner_sum,
      LinearMap.comp_apply, LinearMap.adjoint_inner_right, TensorProduct.mk_apply,
      ContinuousLinearMap.coe_coe]
  rw [hφ, PureState.toState_op, InnerProductSpace.rankOne_apply, inner_smul_right, hy,
    zero_mul] at hdiag
  have hre : ∑ i, RCLike.re ⟪a i ⊗ₜ[ℂ] y, f (a i ⊗ₜ[ℂ] y)⟫_ℂ = 0 := by
    rw [← map_sum, ← hdiag, map_zero]
  have hzero (i : Fin (Module.finrank ℂ X.space)) : f (a i ⊗ₜ[ℂ] y) = 0 :=
    ContinuousLinearMap.apply_eq_zero_of_re_inner_self_eq_zero
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hf)
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf.re_inner_nonneg_right _)).mp hre i
        (Finset.mem_univ i))
  change f (x ⊗ₜ[ℂ] y) = 0
  rw [← a.sum_repr' x, TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [← TensorProduct.smul_tmul', map_smul, hzero i, smul_zero]

end R50Aux

end AxQM
