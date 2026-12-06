/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.PartialTrace

/-!
# Partial traces at the `QSystem` spelling

Port of the the Wilde formalization (Apache-2.0) file. `LinearMap.partialTraceRight` / `partialTraceLeft` are
stated for `E ⊗[𝕜] F` at the bare-`LinearMap` tier, while channel notions live on `(S ⊗ T).space`
at the continuous tier. The `show` changes the ambient type by defeq (`QSystem.compose` unfolds to
`S.space ⊗[ℂ] T.space`), and `LinearMap.toContinuousLinearMap` returns the result to the CLM tier.

* `Wilde.Core.partialTraceRightQ`, `Wilde.Core.partialTraceRightQ_coe`;
* `Wilde.Core.partialTraceLeftQ`, `Wilde.Core.partialTraceLeftQ_coe`.

The `_coe` lemmas pin that these are the corpus partial traces (Wilde Def 4.3.4; N&C §2.4.3).
-/

open AxQM
open scoped TensorProduct

namespace Wilde.Core

/-- Partial trace over the RIGHT factor, at the `QSystem` spelling, on continuous maps. -/
noncomputable def partialTraceRightQ {S T : QSystem} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ T.space)
    (X : (S ⊗ T).space →L[ℂ] (S ⊗ T).space) : S.space →L[ℂ] S.space :=
  LinearMap.toContinuousLinearMap
    (LinearMap.partialTraceRight b
      (show (S.space ⊗[ℂ] T.space) →ₗ[ℂ] (S.space ⊗[ℂ] T.space) from X.toLinearMap))

/-- It really is the corpus's partial trace, not a lookalike. -/
theorem partialTraceRightQ_coe {S T : QSystem} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ T.space) (X : (S ⊗ T).space →L[ℂ] (S ⊗ T).space) :
    (partialTraceRightQ b X : S.space →ₗ[ℂ] S.space)
      = LinearMap.partialTraceRight b
          (show (S.space ⊗[ℂ] T.space) →ₗ[ℂ] (S.space ⊗[ℂ] T.space) from X.toLinearMap) :=
  LinearMap.coe_toContinuousLinearMap _

/-- Partial trace over the LEFT factor, at the `QSystem` spelling, on continuous maps. -/
noncomputable def partialTraceLeftQ {S T : QSystem} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ S.space)
    (X : (S ⊗ T).space →L[ℂ] (S ⊗ T).space) : T.space →L[ℂ] T.space :=
  LinearMap.toContinuousLinearMap
    (LinearMap.partialTraceLeft b
      (show (S.space ⊗[ℂ] T.space) →ₗ[ℂ] (S.space ⊗[ℂ] T.space) from X.toLinearMap))

/-- It really is the corpus's left partial trace, not a lookalike. -/
theorem partialTraceLeftQ_coe {S T : QSystem} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ S.space) (X : (S ⊗ T).space →L[ℂ] (S ⊗ T).space) :
    (partialTraceLeftQ b X : T.space →ₗ[ℂ] T.space)
      = LinearMap.partialTraceLeft b
          (show (S.space ⊗[ℂ] T.space) →ₗ[ℂ] (S.space ⊗[ℂ] T.space) from X.toLinearMap) :=
  LinearMap.coe_toContinuousLinearMap _

end Wilde.Core
