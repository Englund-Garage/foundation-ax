import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.Evolution
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.NC.Ch2.Exercise2_81

open scoped TensorProduct InnerProductSpace

noncomputable section
namespace AxQM
namespace R50Aux.Exercise2_81

/-- The reduced density operator records the Gram matrix of reference coefficients. -/
theorem gram_reduced {S R : QSystem} (ψ : PureState (S.compose R)) (x y : S.space) :
    ⟪TensorProduct.contractFst x ψ.vec, TensorProduct.contractFst y ψ.vec⟫_ℂ =
      ⟪y, ψ.toState.reducedLeft.op x⟫_ℂ := by
  dsimp only [QSystem.compose, QSystem.ofModel] at ψ ⊢
  let b := stdOrthonormalBasis ℂ R.space
  have hc (a : S.space) (z : S.space ⊗[ℂ] R.space) (r : R.space) :
      ⟪TensorProduct.contractFst a z, r⟫_ℂ = ⟪z, a ⊗ₜ[ℂ] r⟫_ℂ := by
    induction z with
    | tmul s t => simp [TensorProduct.contractFst_tmul, inner_smul_left,
        TensorProduct.inner_tmul]
    | add z w hz hw => simp [map_add, inner_add_left, hz, hw]
  have hd (r : R.space) (z : S.space ⊗[ℂ] R.space) :
      ⟪y, TensorProduct.rid ℂ S.space ((innerₛₗ ℂ r).lTensor S.space z)⟫_ℂ =
        ⟪y ⊗ₜ[ℂ] r, z⟫_ℂ := by
    induction z with
    | tmul s t => simp [TensorProduct.inner_tmul, inner_smul_right, mul_comm]
    | add z w hz hw => simp [map_add, inner_add_right, hz, hw]
  change _ = ⟪y, LinearMap.partialTraceRight b
    ((InnerProductSpace.rankOne ℂ ψ.vec ψ.vec).toLinearMap) x⟫_ℂ
  rw [LinearMap.partialTraceRight_apply_rid, inner_sum, ← b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    map_smul, inner_smul_right, hd, hc]
  rw [← inner_conj_symm (b j) (TensorProduct.contractFst y ψ.vec), hc]
  exact congrArg (fun c : ℂ => ⟪ψ.vec, x ⊗ₜ[ℂ] b j⟫_ℂ * c)
    (inner_conj_symm (𝕜 := ℂ) (y ⊗ₜ[ℂ] b j) ψ.vec)

/-- Equal finite Gram matrices are related by an isometry of the ambient space. -/
theorem exists_isometry_of_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] (v w : ι → E)
    (h : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, U (v i) = w i := by
  classical
  let A := Fintype.linearCombination ℂ v
  let B := Fintype.linearCombination ℂ w
  have hn (c : ι → ℂ) : ‖B c‖ = ‖A c‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    congr 2
    simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, h]
  obtain ⟨r, hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have har (s : LinearMap.range A) : A (r s) = s :=
    congrArg Subtype.val (LinearMap.congr_fun hr s)
  let L : LinearMap.range A →ₗᵢ[ℂ] E :=
    { B.comp r with
      norm_map' := fun s => by
        change ‖B (r s)‖ = ‖(s : E)‖
        rw [hn, har] }
  have hL (c : ι → ℂ) : L ⟨A c, LinearMap.mem_range_self A c⟩ = B c := by
    change B (r ⟨A c, _⟩) = B c
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, hn, map_sub, har, sub_self, norm_zero]
  let U := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective L.extend.injective)
  refine ⟨U, fun i => ?_⟩
  have hi := hL (Pi.single i 1)
  simp only [A, B, Fintype.linearCombination_apply_single, one_smul] at hi
  change L.extend (v i) = w i
  rw [← hi]
  exact L.extend_apply ⟨v i, by
    have := LinearMap.mem_range_self A (Pi.single i 1)
    simpa [A] using this⟩

end R50Aux.Exercise2_81

end AxQM
