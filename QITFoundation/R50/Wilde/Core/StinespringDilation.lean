/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
-- ctx7-exempt: lane rules forbid network use; APIs read from the pinned upstream Mathlib source.

/-!
# Stinespring: the dilation of a Kraus family

Infrastructure; it claims no Wilde item. The dilation of a family of operators is a statement about
linear maps and an orthonormal basis, so nothing here mentions a `QSystem`, a `State` or a channel
predicate.

The corpus goes **dilation → Kraus** (`LinearMap.partialTraceRight_conj_eq_sum_krausOp`, N&C Ex 8.3);
this file supplies the **converse**:

* `dilationOf b E = ∑ k, tmulRightVec (b k) ∘ₗ E k` — the Stinespring dilation `x ↦ ∑ₖ (Eₖ x) ⊗ bₖ`;
* `krausOp_dilationOf` — its Kraus operators are the family you started from;
* `adjoint_dilationOf_comp_self` — `V† V = ∑ₖ Eₖ† Eₖ`, so `V` is an isometry exactly when the family
  is complete;
* `partialTraceRight_conj_dilationOf` — discarding the environment returns the Kraus sum,
  `Tr_F (V ρ V†) = ∑ₖ Eₖ ρ Eₖ†`.

Ported from upstream-Wilde (Apache-2.0) for the R50 rebuild of ax-foundations (Wilde §5.2, the
isometric extension of a channel; N&C §8.2.3). `LinearMap.leftDilation` is the mirror construction
with the environment on the left.
-/

open LinearMap TensorProduct

open scoped TensorProduct

noncomputable section

namespace Wilde.Core

variable {𝕜 : Type*} [RCLike 𝕜]
  {Hin Eout F : Type*}
  [NormedAddCommGroup Hin] [InnerProductSpace 𝕜 Hin] [FiniteDimensional 𝕜 Hin]
  [NormedAddCommGroup Eout] [InnerProductSpace 𝕜 Eout] [FiniteDimensional 𝕜 Eout]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Stinespring dilation of a Kraus family: `x ↦ ∑ₖ (Eₖ x) ⊗ bₖ`. -/
def dilationOf (b : OrthonormalBasis ι 𝕜 F) (E : ι → Hin →ₗ[𝕜] Eout) :
    Hin →ₗ[𝕜] Eout ⊗[𝕜] F :=
  ∑ k, tmulRightVec (b k) ∘ₗ E k

omit [FiniteDimensional 𝕜 Hin] [FiniteDimensional 𝕜 Eout] [FiniteDimensional 𝕜 F] in
/-- Its Kraus operators are the family you started from. -/
theorem krausOp_dilationOf (b : OrthonormalBasis ι 𝕜 F) (E : ι → Hin →ₗ[𝕜] Eout) (k : ι) :
    krausOp b (dilationOf b E) k = E k := by
  ext x
  simp [krausOp, dilationOf, restrictRight, tmulRightVec, b.inner_eq_ite]

/-- The dilation is an isometry exactly when the Kraus family is complete. -/
theorem adjoint_dilationOf_comp_self (b : OrthonormalBasis ι 𝕜 F) (E : ι → Hin →ₗ[𝕜] Eout) :
    adjoint (dilationOf b E) ∘ₗ dilationOf b E = ∑ k, adjoint (E k) ∘ₗ E k := by
  have h : adjoint (dilationOf b E) = ∑ k, adjoint (E k) ∘ₗ restrictRight b k := by
    simp only [dilationOf, map_sum, adjoint_comp, tmulRightVec, adjoint_flip_mk, restrictRight_eq_rid_lTensor]
  rw [h]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := LinearMap.congr_fun (krausOp_dilationOf b E k) x
  simp only [krausOp, LinearMap.comp_apply] at hk
  rw [hk]

/-- Discarding the environment from the dilation's conjugation returns the Kraus sum. -/
theorem partialTraceRight_conj_dilationOf (b : OrthonormalBasis ι 𝕜 F)
    (E : ι → Hin →ₗ[𝕜] Eout) (ρ : Hin →ₗ[𝕜] Hin) :
    partialTraceRight b (dilationOf b E ∘ₗ ρ ∘ₗ adjoint (dilationOf b E))
      = ∑ k, E k ∘ₗ ρ ∘ₗ adjoint (E k) := by
  rw [partialTraceRight_conj_eq_sum_krausOp]
  simp only [krausOp_dilationOf]

end Wilde.Core
