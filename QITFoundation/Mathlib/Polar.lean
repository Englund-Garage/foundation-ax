/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Isomorphisms
import QITFoundation.Mathlib.TraceNorm
import ToMathlib.Analysis.InnerProductSpace.TraceNormUnitary

/-!
# The polar decomposition and trace-norm duality with unitaries

Over `𝕜 = ℝ` or `ℂ`, in finite dimension:

* `ContinuousLinearMap.exists_mem_unitary_eq_mul_absoluteValue`: every operator is a unitary times
  its absolute value, `A = U |A|` (Nielsen & Chuang, Theorem 2.3);
* `ContinuousLinearMap.isGreatest_norm_trace_mul_unitary`: `‖A‖₁ = max_U |Tr(A U)|` over unitaries
  (Wilde, Property 9.1.6, eq. (9.16); Nielsen & Chuang, Lemma 9.5).
-/

open scoped InnerProductSpace
open InnerProductSpace Module

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace E]

-- provenance: a unitary is an isometry (N&C eq. (2.36)); Mathlib's LinearIsometry bound, specialised.
omit [FiniteDimensional 𝕜 E] in
/-- A unitary operator has norm at most one (Mathlib's `CStarRing.norm_of_mem_unitary` also needs a
nontrivial space). -/
theorem norm_le_one_of_mem_unitary {U : E →L[𝕜] E} (hU : U ∈ unitary (E →L[𝕜] E)) : ‖U‖ ≤ 1 :=
  (Unitary.linearIsometryEquiv ⟨U, hU⟩).toLinearIsometry.norm_toContinuousLinearMap_le

-- provenance: N&C §2.1.10, Theorem 2.3, eq. (2.79) (A = U J with J = √(A†A) and U unitary). The
-- isometry `|A| x ↦ A x` on the range of `|A|` is extended to a unitary.
/-- The polar decomposition: every operator is a unitary times its absolute value. -/
theorem exists_mem_unitary_eq_mul_absoluteValue (A : E →L[𝕜] E) :
    ∃ U ∈ unitary (E →L[𝕜] E), A = U * A.absoluteValue := by
  set P : E →ₗ[𝕜] E := A.toLinearMap.absoluteValue
  have hker : LinearMap.ker P ≤ LinearMap.ker (A : E →ₗ[𝕜] E) := fun x hx => by
    simp only [LinearMap.mem_ker, coe_coe] at hx ⊢
    have h := LinearMap.norm_absoluteValue_apply A.toLinearMap x
    change ‖P x‖ = ‖A x‖ at h
    rw [← norm_eq_zero, ← h, hx, norm_zero]
  let L₀ : LinearMap.range P →ₗ[𝕜] E :=
    ((LinearMap.ker P).liftQ (A : E →ₗ[𝕜] E) hker).comp
      (LinearMap.quotKerEquivRange P).symm.toLinearMap
  have hL₀ : ∀ x, L₀ ⟨P x, LinearMap.mem_range_self P x⟩ = A x := fun x => by
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show (⟨P x, LinearMap.mem_range_self P x⟩ : LinearMap.range P) =
      LinearMap.quotKerEquivRange P (Submodule.Quotient.mk x) from rfl, LinearEquiv.symm_apply_apply]
    rfl
  let L : LinearMap.range P →ₗᵢ[𝕜] E :=
    { toLinearMap := L₀
      norm_map' := by
        rintro ⟨y, x, rfl⟩
        change ‖L₀ ⟨P x, LinearMap.mem_range_self P x⟩‖ = ‖P x‖
        rw [hL₀]
        exact (LinearMap.norm_absoluteValue_apply A.toLinearMap x).symm }
  let V : E ≃ₗᵢ[𝕜] E := L.extend.toLinearIsometryEquiv rfl
  refine ⟨(V : E →L[𝕜] E), ((Unitary.linearIsometryEquiv (𝕜 := 𝕜) (H := E)).symm V).2, ?_⟩
  ext x
  change A x = L.extend (P x)
  rw [show L.extend (P x) =
    L.extend (⟨P x, LinearMap.mem_range_self P x⟩ : LinearMap.range P) from rfl,
    LinearIsometry.extend_apply]
  exact (hL₀ x).symm

end ContinuousLinearMap
