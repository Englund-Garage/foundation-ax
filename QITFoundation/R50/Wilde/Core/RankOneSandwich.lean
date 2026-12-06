import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ToMathlib.Analysis.InnerProductSpace.OperatorSumChoi
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
-- ctx7-exempt: lane rules forbid network use; APIs read from the pinned upstream Mathlib source.

/-!
# The rank-one sandwich

`(|w⟩⟨v| ⊗ 1) ρ (|v⟩⟨w| ⊗ 1) = |w⟩⟨w| ⊗ Tr_E[(|v⟩⟨v| ⊗ 1) ρ]` at the LinearMap tier, through the
factorisation `|w⟩⟨v| ⊗ 1 = (w ⊗ ·) ∘ (⟨v| ⊗ 1)` and `Tr_E[(|v⟩⟨v| ⊗ 1) ρ] = ⟨v| ρ |v⟩`. This is the
computation behind Wilde's Exercise 11.9.7 (rank-one `Γ`): the post-measurement operator of a rank-one
element is a product.

Ported from upstream-Wilde (Apache-2.0) for the R50 rebuild of ax-foundations. Instance binders are those
the proofs use: none of the six statements needs `FiniteDimensional`.
-/

open scoped TensorProduct InnerProductSpace
open InnerProductSpace


namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {ι : Type*} [Fintype ι]

/-- `(v ⊗ ·) ∘ T ∘ ⟨v| = |v⟩⟨v| ⊗ T`. -/
theorem tmulLeftVec_comp_comp_contractFst (v : E) (T : F →ₗ[𝕜] F) :
    tmulLeftVec v ∘ₗ T ∘ₗ TensorProduct.contractFst v
      = TensorProduct.map (rankOne 𝕜 v v : E →ₗ[𝕜] E) T := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [TensorProduct.contractFst_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]

/-- `restrictLeft b i ∘ (|v⟩⟨v| ⊗ 1) = ⟨bᵢ, v⟩ • ⟨v| ⊗ 1`. -/
theorem restrictLeft_comp_tensorMap_rankOne_self_id (b : OrthonormalBasis ι 𝕜 E) (v : E) (i : ι) :
    (restrictLeft b i : E ⊗[𝕜] F →ₗ[𝕜] F)
        ∘ₗ TensorProduct.map (rankOne 𝕜 v v : E →ₗ[𝕜] E) LinearMap.id
      = ⟪b i, v⟫_𝕜 • TensorProduct.contractFst v := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [restrictLeft, TensorProduct.contractFst_tmul, mul_smul]
  rw [smul_comm]

/-- `∑ᵢ ⟨bᵢ, v⟩ • embedLeft b i = (v ⊗ ·)`. -/
theorem sum_inner_smul_embedLeft (b : OrthonormalBasis ι 𝕜 E) (v : E) :
    ∑ i, ⟪b i, v⟫_𝕜 • (embedLeft b i : F →ₗ[𝕜] E ⊗[𝕜] F) = tmulLeftVec v := by
  refine LinearMap.ext fun y ↦ ?_
  rw [LinearMap.sum_apply, tmulLeftVec_apply]
  simp only [LinearMap.smul_apply, embedLeft, TensorProduct.mk_apply]
  simp_rw [TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul, b.sum_repr' v]

/-- `Tr_E[(|v⟩⟨v| ⊗ 1) ρ] = ⟨v| ρ |v⟩` (partial contraction). -/
theorem partialTraceLeft_tensorMap_rankOne_self_id_comp (b : OrthonormalBasis ι 𝕜 E) (v : E)
    (ρ : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    partialTraceLeft b (TensorProduct.map (rankOne 𝕜 v v : E →ₗ[𝕜] E) LinearMap.id ∘ₗ ρ)
      = TensorProduct.contractFst v ∘ₗ ρ ∘ₗ tmulLeftVec v := by
  refine LinearMap.ext fun y ↦ ?_
  rw [partialTraceLeft_eq_sum, ← sum_inner_smul_embedLeft b v]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun
    (restrictLeft_comp_tensorMap_rankOne_self_id (F := F) b v i) (ρ (embedLeft b i y))

/-- `|w⟩⟨v| ⊗ 1 = (w ⊗ ·) ∘ (⟨v| ⊗ 1)`. -/
theorem tensorMap_rankOne_id (w v : E) :
    TensorProduct.map (rankOne 𝕜 w v : E →ₗ[𝕜] E) (LinearMap.id : F →ₗ[𝕜] F)
      = tmulLeftVec w ∘ₗ TensorProduct.contractFst v := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [TensorProduct.contractFst_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul]

/-- **The rank-one sandwich, two vectors**:
`(|w⟩⟨v| ⊗ 1) ρ (|v⟩⟨w| ⊗ 1) = |w⟩⟨w| ⊗ Tr_E[(|v⟩⟨v| ⊗ 1) ρ]`. -/
theorem tensorMap_rankOne_id_comp_comp (b : OrthonormalBasis ι 𝕜 E) (w v : E)
    (ρ : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    TensorProduct.map (rankOne 𝕜 w v : E →ₗ[𝕜] E) LinearMap.id ∘ₗ ρ
        ∘ₗ TensorProduct.map (rankOne 𝕜 v w : E →ₗ[𝕜] E) LinearMap.id
      = TensorProduct.map (rankOne 𝕜 w w : E →ₗ[𝕜] E)
          (partialTraceLeft b (TensorProduct.map (rankOne 𝕜 v v : E →ₗ[𝕜] E) LinearMap.id ∘ₗ ρ)) := by
  rw [partialTraceLeft_tensorMap_rankOne_self_id_comp, tensorMap_rankOne_id w v, tensorMap_rankOne_id v w,
    ← tmulLeftVec_comp_comp_contractFst]
  simp only [LinearMap.comp_assoc]

end LinearMap
