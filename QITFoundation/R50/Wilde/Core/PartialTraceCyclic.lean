import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Partial-trace cyclicity on the traced factor, positivity, and the sandwich bound.
Port of the Apache-2.0 formalization of Wilde's text by the same author, for Wilde Theorem 11.9.5. -/

open scoped TensorProduct InnerProductSpace
namespace LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {ι₁ : Type*} [Fintype ι₁]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- Operators acting on separate tensor factors commute. -/
theorem tensorMap_id_comp_tensorMap_id_comm (S : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] F) :
    TensorProduct.map S LinearMap.id ∘ₗ TensorProduct.map LinearMap.id B
      = TensorProduct.map LinearMap.id B ∘ₗ TensorProduct.map S LinearMap.id := by
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
  simp

/-- Cyclicity on the traced factor. -/
theorem partialTraceLeft_comp_tensorMap_id_left (b : OrthonormalBasis ι₁ 𝕜 E)
    (S : E →ₗ[𝕜] E) (T : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    partialTraceLeft b (T ∘ₗ TensorProduct.map S LinearMap.id)
      = partialTraceLeft b (TensorProduct.map S LinearMap.id ∘ₗ T) := by
  refine sub_eq_zero.mp <| eq_zero_of_trace_adjoint_comp_self_eq_zero _ ?_
  set Δ := partialTraceLeft b (T ∘ₗ TensorProduct.map S LinearMap.id)
    - partialTraceLeft b (TensorProduct.map S LinearMap.id ∘ₗ T) with hΔ
  rw [hΔ, LinearMap.comp_sub, map_sub, sub_eq_zero,
    (trace_tensorMap_id_comp_eq_trace_comp_partialTraceLeft b Δ.adjoint _).symm,
    (trace_tensorMap_id_comp_eq_trace_comp_partialTraceLeft b Δ.adjoint _).symm]
  rw [← LinearMap.comp_assoc, trace_comp_comm', ← LinearMap.comp_assoc,
    tensorMap_id_comp_tensorMap_id_comm, LinearMap.comp_assoc]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- Restriction to an eigenvector slot scales by its real eigenvalue. -/
theorem restrictLeft_comp_tensorMap_id_left_of_eigen (b : OrthonormalBasis ι₁ 𝕜 E) {Q : E →ₗ[𝕜] E}
    (hQ : Q.IsSymmetric) {k : ι₁} {q : ℝ} (hk : Q (b k) = (q : 𝕜) • b k) :
    (restrictLeft b k : E ⊗[𝕜] F →ₗ[𝕜] F) ∘ₗ TensorProduct.map Q LinearMap.id
      = (q : 𝕜) • restrictLeft b k := by
  refine TensorProduct.ext' fun x y ↦ ?_
  change ⟪b k, Q x⟫_𝕜 • y = (q : 𝕜) • (⟪b k, x⟫_𝕜 • y)
  rw [← hQ (b k) x, hk, inner_smul_left, RCLike.conj_ofReal, smul_smul]

/-- A positive operator on the traced factor preserves positivity after tracing. -/
theorem partialTraceLeft_tensorMap_id_comp_isPositive (b : OrthonormalBasis ι₁ 𝕜 E)
    {Q : E →ₗ[𝕜] E} (hQ : Q.IsPositive) {W : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F} (hW : W.IsPositive) :
    (partialTraceLeft b (TensorProduct.map Q LinearMap.id ∘ₗ W)).IsPositive := by
  classical
  set b' := hQ.isSymmetric.eigenvectorBasis rfl with hb'
  rw [partialTraceLeft_eq_of_basis b b', partialTraceLeft_eq_sum]
  refine isPositive_sum _ fun k _ ↦ ?_
  simp only [← LinearMap.comp_assoc]
  rw [restrictLeft_comp_tensorMap_id_left_of_eigen b' hQ.isSymmetric
    (hQ.isSymmetric.apply_eigenvectorBasis rfl k), LinearMap.smul_comp, LinearMap.smul_comp]
  refine IsPositive.smul_of_nonneg ?_ ?_
  · have := hW.conj_adjoint (restrictLeft b' k)
    rwa [adjoint_restrictLeft] at this
  · exact RCLike.ofReal_nonneg.mpr (hQ.nonneg_eigenvalues rfl k)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- Tensoring and composing distributes over a scalar identity minus a sum. -/
theorem tensorMap_smul_id_sub_sum_id_comp {κ : Type*} [Fintype κ] (S : κ → E →ₗ[𝕜] E) (c : 𝕜)
    (ρ : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) :
    TensorProduct.map (c • LinearMap.id - ∑ k, S k) (LinearMap.id : F →ₗ[𝕜] F) ∘ₗ ρ
      = c • ρ - ∑ k, TensorProduct.map (S k) LinearMap.id ∘ₗ ρ := by
  have hmap : TensorProduct.map (c • LinearMap.id - ∑ k, S k) (LinearMap.id : F →ₗ[𝕜] F)
      = c • LinearMap.id - ∑ k, TensorProduct.map (S k) LinearMap.id := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp [TensorProduct.sub_tmul, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
  rw [hmap, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.id_comp]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp [LinearMap.sum_apply]

/-- The partial-trace sandwich bound, expressed as positivity of the difference. -/
theorem partialTraceLeft_sum_conj_le (b : OrthonormalBasis ι₁ 𝕜 E) {κ : Type*} [Fintype κ]
    (T : κ → E →ₗ[𝕜] E) {c : ℝ}
    (hT : ((c : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E) - ∑ k, adjoint (T k) ∘ₗ T k).IsPositive)
    {ρ : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F} (hρ : ρ.IsPositive) :
    ((c : 𝕜) • partialTraceLeft b ρ
      - ∑ k, partialTraceLeft b (TensorProduct.map (T k) LinearMap.id ∘ₗ ρ
          ∘ₗ TensorProduct.map (adjoint (T k)) LinearMap.id)).IsPositive := by
  have h1 : ∀ k, partialTraceLeft b (TensorProduct.map (T k) LinearMap.id ∘ₗ ρ
        ∘ₗ TensorProduct.map (adjoint (T k)) LinearMap.id)
      = partialTraceLeft b (TensorProduct.map (adjoint (T k) ∘ₗ T k) LinearMap.id ∘ₗ ρ) := by
    intro k
    rw [← LinearMap.comp_assoc, partialTraceLeft_comp_tensorMap_id_left, ← LinearMap.comp_assoc,
      ← TensorProduct.map_comp, LinearMap.id_comp]
  simp_rw [h1]
  have h2 : (c : 𝕜) • partialTraceLeft b ρ
      - ∑ k, partialTraceLeft b (TensorProduct.map (adjoint (T k) ∘ₗ T k) LinearMap.id ∘ₗ ρ)
      = partialTraceLeft b (TensorProduct.map ((c : 𝕜) • LinearMap.id - ∑ k, adjoint (T k) ∘ₗ T k)
          LinearMap.id ∘ₗ ρ) := by
    rw [tensorMap_smul_id_sub_sum_id_comp]
    simp_rw [← partialTraceLeftLM_apply]
    rw [map_sub, map_smul, map_sum]
  rw [h2]
  exact partialTraceLeft_tensorMap_id_comp_isPositive b hT hρ
end LinearMap
