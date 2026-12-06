/-
The operator-sum representation of the left partial trace of a conjugation.
Ported from the Apache-2.0 formalization of Wilde's text by the same author.
The left factor is contracted; no isometry hypothesis on the dilation is needed.
-/
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped TensorProduct

namespace Wilde.Core.LinearMap

open _root_.LinearMap

section KrausFromDilationLeft

variable {𝕜 Hin E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Hin] [InnerProductSpace 𝕜 Hin] [FiniteDimensional 𝕜 Hin]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {ι : Type*} [Fintype ι]

/-- The operation element obtained by contracting the left factor against `b k`. -/
noncomputable def krausOpLeft (b : OrthonormalBasis ι 𝕜 E)
    (V : Hin →ₗ[𝕜] E ⊗[𝕜] F) (k : ι) : Hin →ₗ[𝕜] F :=
  restrictLeft b k ∘ₗ V

omit [FiniteDimensional 𝕜 Hin] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
@[simp]
theorem krausOpLeft_apply (b : OrthonormalBasis ι 𝕜 E)
    (V : Hin →ₗ[𝕜] E ⊗[𝕜] F) (k : ι) (x : Hin) :
    krausOpLeft b V k x = restrictLeft b k (V x) := rfl

/-- The adjoint operation element embeds the left basis vector before applying `V†`. -/
theorem adjoint_krausOpLeft (b : OrthonormalBasis ι 𝕜 E)
    (V : Hin →ₗ[𝕜] E ⊗[𝕜] F) (k : ι) :
    adjoint (krausOpLeft b V k) = adjoint V ∘ₗ embedLeft b k := by
  rw [krausOpLeft, adjoint_comp, adjoint_restrictLeft]

/-- The left partial trace of a conjugation is the sum over left-contracted operation elements. -/
theorem partialTraceLeft_conj_eq_sum_krausOpLeft (b : OrthonormalBasis ι 𝕜 E)
    (V : Hin →ₗ[𝕜] E ⊗[𝕜] F) (ρ : Hin →ₗ[𝕜] Hin) :
    partialTraceLeft b (V ∘ₗ ρ ∘ₗ adjoint V) =
      ∑ k, krausOpLeft b V k ∘ₗ ρ ∘ₗ adjoint (krausOpLeft b V k) := by
  rw [partialTraceLeft_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adjoint_krausOpLeft, krausOpLeft]
  simp only [comp_assoc]

end KrausFromDilationLeft

end Wilde.Core.LinearMap
