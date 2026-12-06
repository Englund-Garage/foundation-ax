import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.TensorProduct
-- ctx7-exempt: lane rules forbid network use; APIs read from the pinned upstream Mathlib source.

/-!
# The register-first dilation `x ↦ ∑ₖ bₖ ⊗ (Vₖ x)`

`Wilde.Core.dilationOf` puts the environment on the RIGHT (`x ↦ ∑ₖ Eₖ x ⊗ bₖ`); the corpus's
`State.condVonNeumannEntropy` conditions on the RIGHT factor, so an isometric extension whose
register is the CONDITIONED system (Wilde's `Z` in Theorem 11.9.5, `H(Z|Z'AB)`) must put the register
on the LEFT. This file is that dilation at the LinearMap tier, with the four identities the proof of
Theorem 11.9.5 uses: `restrictLeft b k ∘ V = Vₖ`, `V†V = ∑ Vₖ†Vₖ`, `V†(1 ⊗ Y)V = ∑ Vₖ†YVₖ`,
`Tr_Z[VρV†] = ∑ VₖρVₖ†`, hence `V†(1 ⊗ Tr_Z[VρV†])V = ∑ₖ∑ₗ (Vₖ†Vₗ)ρ(Vₖ†Vₗ)†`.

Ported from upstream-Wilde (Apache-2.0) for the R50 rebuild of ax-foundations; `adjoint_tensorMap` is
upstream Mathlib's `TensorProduct.adjoint_map` specialised to endomorphisms.
-/

open scoped TensorProduct InnerProductSpace


namespace LinearMap

variable {𝕜 Z H R E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  [NormedAddCommGroup R] [InnerProductSpace 𝕜 R] [FiniteDimensional 𝕜 R]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The register-first dilation `x ↦ ∑ₖ bₖ ⊗ (Vₖ x)`. -/
noncomputable def leftDilation (b : OrthonormalBasis ι 𝕜 Z) (V : ι → H →ₗ[𝕜] R) :
    H →ₗ[𝕜] Z ⊗[𝕜] R :=
  ∑ k, embedLeft b k ∘ₗ V k

omit [FiniteDimensional 𝕜 Z] [FiniteDimensional 𝕜 H] [FiniteDimensional 𝕜 R] in
theorem restrictLeft_comp_leftDilation (b : OrthonormalBasis ι 𝕜 Z) (V : ι → H →ₗ[𝕜] R) (k : ι) :
    restrictLeft b k ∘ₗ leftDilation b V = V k := by
  refine LinearMap.ext fun x ↦ ?_
  simp [leftDilation, embedLeft, restrictLeft, b.inner_eq_ite]

omit [DecidableEq ι] in
theorem adjoint_leftDilation (b : OrthonormalBasis ι 𝕜 Z) (V : ι → H →ₗ[𝕜] R) :
    adjoint (leftDilation b V) = ∑ k, adjoint (V k) ∘ₗ restrictLeft b k := by
  unfold leftDilation
  rw [map_sum]
  simp_rw [LinearMap.adjoint_comp, adjoint_embedLeft]

theorem adjoint_leftDilation_comp_self (b : OrthonormalBasis ι 𝕜 Z) (V : ι → H →ₗ[𝕜] R) :
    adjoint (leftDilation b V) ∘ₗ leftDilation b V = ∑ k, adjoint (V k) ∘ₗ V k := by
  rw [adjoint_leftDilation]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := LinearMap.congr_fun (restrictLeft_comp_leftDilation b V k) x
  simp only [LinearMap.comp_apply] at h
  rw [h]

theorem adjoint_leftDilation_comp_tensorMap_id_comp (b : OrthonormalBasis ι 𝕜 Z)
    (V : ι → H →ₗ[𝕜] R) (Y : R →ₗ[𝕜] R) :
    adjoint (leftDilation b V) ∘ₗ TensorProduct.map LinearMap.id Y ∘ₗ leftDilation b V
      = ∑ k, adjoint (V k) ∘ₗ Y ∘ₗ V k := by
  rw [adjoint_leftDilation]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have h1 := LinearMap.congr_fun (restrictLeft_comp_tensorMap_id b Y k) (leftDilation b V x)
  have h2 := LinearMap.congr_fun (restrictLeft_comp_leftDilation b V k) x
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, h2]

theorem partialTraceLeft_conj_leftDilation (b : OrthonormalBasis ι 𝕜 Z) (V : ι → H →ₗ[𝕜] R)
    (ρ : H →ₗ[𝕜] H) :
    partialTraceLeft b (leftDilation b V ∘ₗ ρ ∘ₗ adjoint (leftDilation b V))
      = ∑ k, V k ∘ₗ ρ ∘ₗ adjoint (V k) := by
  rw [partialTraceLeft_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hL : restrictLeft b k ∘ₗ leftDilation b V = V k := restrictLeft_comp_leftDilation b V k
  have hR : adjoint (leftDilation b V) ∘ₗ embedLeft b k = adjoint (V k) := by
    rw [← hL, LinearMap.adjoint_comp, adjoint_restrictLeft]
  calc restrictLeft b k ∘ₗ (leftDilation b V ∘ₗ ρ ∘ₗ adjoint (leftDilation b V)) ∘ₗ embedLeft b k
      = (restrictLeft b k ∘ₗ leftDilation b V) ∘ₗ ρ
          ∘ₗ (adjoint (leftDilation b V) ∘ₗ embedLeft b k) := by
        simp only [LinearMap.comp_assoc]
    _ = _ := by rw [hL, hR]

/-- `V† (1 ⊗ Tr_Z[V ρ V†]) V = ∑ₖ ∑ₗ (Vₖ† Vₗ) ρ (Vₖ† Vₗ)†`. -/
theorem adjoint_leftDilation_conj_tensorMap_id_partialTraceLeft (b : OrthonormalBasis ι 𝕜 Z)
    (V : ι → H →ₗ[𝕜] R) (ρ : H →ₗ[𝕜] H) :
    adjoint (leftDilation b V) ∘ₗ TensorProduct.map LinearMap.id
        (partialTraceLeft b (leftDilation b V ∘ₗ ρ ∘ₗ adjoint (leftDilation b V)))
        ∘ₗ leftDilation b V
      = ∑ k, ∑ l, (adjoint (V k) ∘ₗ V l) ∘ₗ ρ ∘ₗ adjoint (adjoint (V k) ∘ₗ V l) := by
  rw [partialTraceLeft_conj_leftDilation, adjoint_leftDilation_comp_tensorMap_id_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.adjoint_comp,
    LinearMap.adjoint_adjoint]

/-- Adjoint of a tensor map of endomorphisms. -/
theorem adjoint_tensorMap (A : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] F) :
    adjoint (TensorProduct.map A B) = TensorProduct.map (adjoint A) (adjoint B) :=
  TensorProduct.adjoint_map A B

end LinearMap
