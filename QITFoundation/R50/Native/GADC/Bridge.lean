/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer: hard direction: bridge from `State (qubit ^⊗ₛ n)` to the matrix
layer `Native.GADC.Mat`. Matrices of operators in an orthonormal basis, von Neumann entropy as the
matrix entropy `re tr(η(·))`, the product computational basis of `qubit^⊗n`, and the matrix of the
n-fold GADC Kraus sum. -/
import QITFoundation.R50.Native.GADC.Mat.EnsembleBounds
import QITFoundation.R50.Native.GADC.Block
import QITFoundation.R50.Native.GADC.OneShot

open AxQM Wilde.Core Wilde.Core.Coding Wilde.Ch21 ContinuousLinearMap PiTensorProduct
open scoped InnerProductSpace ComplexOrder

noncomputable section
set_option linter.unusedSectionVars false
namespace Native.GADC.Bridge

section generic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of an operator in an orthonormal basis. -/
def matOf (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) : Matrix ι ι ℂ :=
  LinearMap.toMatrix b.toBasis b.toBasis (T : E →ₗ[ℂ] E)

theorem matOf_apply (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) (i j : ι) :
    matOf b T i j = ⟪b i, T (b j)⟫_ℂ := by
  rw [matOf, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rfl

theorem matOf_comp (b : OrthonormalBasis ι ℂ E) (S T : E →L[ℂ] E) :
    matOf b (S ∘L T) = matOf b S * matOf b T := by
  exact LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis _ _

theorem matOf_adjoint (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) :
    matOf b (adjoint T) = (matOf b T).conjTranspose := by
  ext i j
  rw [matOf_apply, Matrix.conjTranspose_apply, matOf_apply, adjoint_inner_right, ← inner_conj_symm]
  rfl

theorem matOf_sum_smul (b : OrthonormalBasis ι ℂ E) {α : Type*} [Fintype α] (w : α → ℂ)
    (T : α → E →L[ℂ] E) : matOf b (∑ a, w a • T a) = ∑ a, w a • matOf b (T a) := by
  ext i j
  simp [matOf_apply, Matrix.sum_apply]

theorem matOf_sum (b : OrthonormalBasis ι ℂ E) {α : Type*} [Fintype α]
    (T : α → E →L[ℂ] E) : matOf b (∑ a, T a) = ∑ a, matOf b (T a) := by
  ext i j
  simp [matOf_apply, Matrix.sum_apply]

theorem conj_repr_eq (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) :
    b.repr.conjStarAlgEquiv T = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (matOf b T) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  apply WithLp.ofLp_injective
  funext i
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, matOf_apply]
  rw [← b.sum_repr_symm x]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  exact b.repr_apply_apply _ _

theorem vonNeumannEntropy_toEuclideanCLM {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) M).vonNeumannEntropy = Mat.entropy M := by
  rw [ContinuousLinearMap.vonNeumannEntropy_eq_entropy_of_eigenbasis hM.eigenvectorBasis
    (μ := hM.eigenvalues) ?_, Mat.entropy_eq_sum hM, Real.entropy_eq]
  intro i
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul, hM.mulVec_eigenvectorBasis,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem isState_matOf (b : OrthonormalBasis ι ℂ E) {T : E →L[ℂ] E} (hT : T.IsDensityOp) :
    Mat.IsState (matOf b T) := by
  refine ⟨(LinearMap.posSemidef_toMatrix_iff b).2 hT.isPositive.toLinearMap, ?_⟩
  rw [matOf, ← LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  exact hT.trace_eq_one

/-- **Entropy bridge:** for a density operator, `S(T) = re tr η(matrix of T)` in any orthonormal basis. -/
theorem vonNeumannEntropy_eq_matOf (b : OrthonormalBasis ι ℂ E) {T : E →L[ℂ] E}
    (hT : T.IsDensityOp) : T.vonNeumannEntropy = Mat.entropy (matOf b T) := by
  have hH : (matOf b T).IsHermitian := (isState_matOf b hT).1.isHermitian
  rw [← ContinuousLinearMap.vonNeumannEntropy_conjStarAlgEquiv b.repr T, conj_repr_eq,
    vonNeumannEntropy_toEuclideanCLM hH]

end generic

/-- The product computational basis vector `⨂ᵢ |k i⟩` of `qubit^⊗n`. -/
def prodVec (n : ℕ) (k : Fin n → Fin 2) : (qubit ^⊗ₛ n).space :=
  PiTensorProduct.tprod ℂ fun i => qb (k i)

theorem orthonormal_prodVec (n : ℕ) : Orthonormal ℂ (prodVec n) := by
  rw [orthonormal_iff_ite]
  intro k l
  simp only [prodVec]
  erw [PiTensorProduct.inner_tprod_tprod]
  simp_rw [orthonormal_iff_ite.1 qb.orthonormal]
  by_cases h : k = l
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem finrank_tensorPow_qubit (n : ℕ) : Module.finrank ℂ (qubit ^⊗ₛ n).space = 2 ^ n := by
  have h := Module.finrank_eq_card_basis (HilbertTensor.stdBasis ℂ (fun _ : Fin n => qubit.space))
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_fin, finrank_qubit, Finset.prod_const, Finset.card_univ] at h
  exact h

/-- The product computational basis of `qubit^⊗n`, indexed by `Fin n → Fin 2`. -/
def prodBasis (n : ℕ) : OrthonormalBasis (Fin n → Fin 2) ℂ (qubit ^⊗ₛ n).space :=
  OrthonormalBasis.mk (orthonormal_prodVec n)
    ((orthonormal_prodVec n).linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [finrank_tensorPow_qubit]; simp)).ge

theorem prodBasis_apply (n : ℕ) (k : Fin n → Fin 2) : prodBasis n k = prodVec n k := by
  rw [prodBasis, OrthonormalBasis.coe_mk]

theorem matOf_krausPow (γ ν : ℝ) (n : ℕ) (r : Fin n → Fin 4) :
    matOf (prodBasis n) (krausPow (kraus γ ν) n r) = Mat.tensorKraus γ ν n r := by
  ext k l
  rw [matOf_apply, prodBasis_apply, prodBasis_apply]
  simp only [krausPow, prodVec]
  erw [mapCLM_tprod, PiTensorProduct.inner_tprod_tprod]
  simp only [Mat.tensorKraus, Mat.kraus]
  exact Finset.prod_congr rfl fun i _ => ent_toQ (krausMat γ ν (r i)) (k i) (l i)

/-- **Channel bridge:** the matrix of the n-fold GADC Kraus sum is the matrix-layer channel. -/
theorem matOf_krausSum (γ ν : ℝ) (n : ℕ) (X : (qubit ^⊗ₛ n).space →L[ℂ] (qubit ^⊗ₛ n).space) :
    matOf (prodBasis n) (krausSumₗ (krausPow (kraus γ ν) n) X) =
      Mat.channel γ ν n (matOf (prodBasis n) X) := by
  show matOf _ (∑ r, krausPow (kraus γ ν) n r ∘L X ∘L adjoint (krausPow (kraus γ ν) n r)) = _
  simp only [matOf_sum, matOf_comp, matOf_adjoint, matOf_krausPow, Mat.channel, Matrix.mul_assoc]

end Native.GADC.Bridge
