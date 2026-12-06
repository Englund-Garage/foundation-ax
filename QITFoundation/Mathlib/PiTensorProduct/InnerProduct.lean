/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Written from Nielsen & Chuang and Wilde on upstream Mathlib.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.PiTensorProductMap

/-!
# The Hilbert space structure on a finite tensor product of finite-dimensional spaces

For a finite family `E i` of finite-dimensional inner product spaces, the tensor product
`⨂[𝕜] i, E i` carries the inner product with

  `⟪⨂ₜ i, x i, ⨂ₜ i, y i⟫ = ∏ i, ⟪x i, y i⟫`

(Nielsen & Chuang §2.1.7, the inner product on a tensor product, extended to finitely many
factors; Wilde §3.5 and §3.7.4, composite systems of qudits). This is the n-ary analogue of
`TensorProduct.instInnerProductSpace` in `Mathlib.Analysis.InnerProductSpace.TensorProduct`.

## Design: a non-semilinear construction

The binary instance builds the sesquilinear form with the semilinear `TensorProduct.map`. Upstream
`PiTensorProduct.map` and `PiTensorProduct.lift` are only linear, so that route needs a semilinear
refactor of `PiTensorProduct`. In finite dimension it is not needed: we declare the product of the
standard orthonormal bases orthonormal, i.e. we pull back the inner product of
`EuclideanSpace 𝕜 (Π i, Fin (finrank 𝕜 (E i)))` along the coordinate isomorphism of
`Basis.piTensorProduct`, with Mathlib's `NormedAddCommGroup.induced` and `InnerProductSpace.induced`.
The basis is a choice; the inner product is not: `inner_tprod` proves the basis-free
characterization above, and pure tensors span.

## Why a type synonym

Upstream Mathlib already has a global `SeminormedAddCommGroup (⨂[𝕜] i, E i)` instance, the
projective seminorm (`Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm`), which is
not the Hilbert norm. A second, Hilbert, norm on the same type would be a non-defeq instance
diamond, so the Hilbert structure lives on the type synonym `PiTensorProduct.HilbertTensor 𝕜 E`,
with `HilbertTensor.ofTensor : (⨂[𝕜] i, E i) ≃ₗ[𝕜] HilbertTensor 𝕜 E` the identity.

## Main definitions

* `PiTensorProduct.HilbertTensor 𝕜 E` with its `InnerProductSpace 𝕜` instance.
* `PiTensorProduct.HilbertTensor.tprod 𝕜 x`: the pure tensor `⨂ₜ i, x i` in the synonym.
* `PiTensorProduct.mapCLM f`: `⨂ i, f i` as a continuous linear map of Hilbert tensor products.

## Main results

* `PiTensorProduct.HilbertTensor.inner_tprod`, `norm_tprod`.
* `PiTensorProduct.adjoint_mapCLM`, `mapCLM_comp`, `trace_mapCLM`.
* `ContinuousLinearMap.IsPositive.mapCLM`, `ContinuousLinearMap.IsDensityOp.mapCLM` (over `ℂ`).
-/

open scoped TensorProduct InnerProductSpace
open Module

namespace PiTensorProduct

section Synonym

variable {ι : Type*} (𝕜 : Type*) [RCLike 𝕜] (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace 𝕜 (E i)]

-- provenance: N&C §2.1.7 (tensor products), Postulate 4 (§2.2.8); Wilde §3.7.4. New (substrate):
-- the carrier of the restated AxQM.QSystem.piTensor.
/-- The tensor product `⨂[𝕜] i, E i`, as a type synonym that carries the Hilbert-space structure
(see the module docstring for why a synonym is needed). -/
def HilbertTensor : Type _ := ⨂[𝕜] i, E i

namespace HilbertTensor

instance instAddCommGroup : AddCommGroup (HilbertTensor 𝕜 E) :=
  inferInstanceAs (AddCommGroup (⨂[𝕜] i, E i))

instance instModule : Module 𝕜 (HilbertTensor 𝕜 E) :=
  inferInstanceAs (Module 𝕜 (⨂[𝕜] i, E i))

/-- The identity map from the algebraic tensor product to its Hilbert synonym. -/
def ofTensor : (⨂[𝕜] i, E i) ≃ₗ[𝕜] HilbertTensor 𝕜 E := LinearEquiv.refl 𝕜 _

variable {E}

/-- The pure tensor `⨂ₜ i, x i`, in the Hilbert synonym. -/
def tprod (x : Π i, E i) : HilbertTensor 𝕜 E := ofTensor 𝕜 E (PiTensorProduct.tprod 𝕜 x)

variable {𝕜}

/-- Induction on elements of the Hilbert tensor product through scaled pure tensors. -/
@[elab_as_elim]
theorem induction_on {motive : HilbertTensor 𝕜 E → Prop} (z : HilbertTensor 𝕜 E)
    (smul_tprod : ∀ (r : 𝕜) (x : Π i, E i), motive (r • tprod 𝕜 x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  PiTensorProduct.induction_on (motive := fun w => motive (ofTensor 𝕜 E w)) ((ofTensor 𝕜 E).symm z)
    (fun r x => by simpa [tprod] using smul_tprod r x)
    (fun x y hx hy => by simpa using add _ _ hx hy)

end HilbertTensor

end Synonym

namespace HilbertTensor

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, FiniteDimensional 𝕜 (E i)]

variable (𝕜 E) in
/-- The product of the standard orthonormal bases, as a basis of the Hilbert tensor product. -/
noncomputable def stdBasis : Basis (Π i, Fin (finrank 𝕜 (E i))) 𝕜 (HilbertTensor 𝕜 E) :=
  (Basis.piTensorProduct fun i => (stdOrthonormalBasis 𝕜 (E i)).toBasis).map (ofTensor 𝕜 E)

theorem stdBasis_repr_tprod (x : Π i, E i) (p : Π i, Fin (finrank 𝕜 (E i))) :
    (stdBasis 𝕜 E).repr (tprod 𝕜 x) p = ∏ i, ⟪stdOrthonormalBasis 𝕜 (E i) (p i), x i⟫_𝕜 := by
  change (Basis.piTensorProduct fun i => (stdOrthonormalBasis 𝕜 (E i)).toBasis).repr
    (PiTensorProduct.tprod 𝕜 x) p = _
  rw [Basis.piTensorProduct_repr_tprod_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

theorem stdBasis_apply (p : Π i, Fin (finrank 𝕜 (E i))) :
    stdBasis 𝕜 E p = tprod 𝕜 fun i => stdOrthonormalBasis 𝕜 (E i) (p i) := by
  change ofTensor 𝕜 E (Basis.piTensorProduct (fun i => (stdOrthonormalBasis 𝕜 (E i)).toBasis) p) = _
  rw [Basis.piTensorProduct_apply]
  simp only [OrthonormalBasis.coe_toBasis, tprod]

section Inner

/- The coordinates live in `EuclideanSpace 𝕜 (Π i, Fin _)`, whose inner product needs a `Fintype`
instance on the index, hence `DecidableEq ι`; we use the classical one. No statement below
exposes it. -/
open scoped Classical

variable (𝕜 E) in
/-- The coordinate isomorphism onto `EuclideanSpace` given by `stdBasis`. -/
noncomputable def toEuclidean :
    HilbertTensor 𝕜 E ≃ₗ[𝕜] EuclideanSpace 𝕜 (Π i, Fin (finrank 𝕜 (E i))) :=
  (stdBasis 𝕜 E).equivFun.trans (WithLp.linearEquiv 2 𝕜 _).symm

theorem toEuclidean_apply (z : HilbertTensor 𝕜 E) (p : Π i, Fin (finrank 𝕜 (E i))) :
    toEuclidean 𝕜 E z p = (stdBasis 𝕜 E).repr z p := rfl

-- provenance: N&C §2.1.7 (inner product on a tensor product); Wilde §3.5. The norm and inner product
-- are Mathlib's pull-backs along the injective `toEuclidean` (`NormedAddCommGroup.induced`,
-- `InnerProductSpace.induced`, so `⟪x, y⟫ = ⟪toEuclidean x, toEuclidean y⟫` is `inner_induced_eq`);
-- see REUSE.jsonl.
/-- The norm of the Hilbert tensor product, pulled back along `toEuclidean`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HilbertTensor 𝕜 E) :=
  NormedAddCommGroup.induced _ _ (toEuclidean 𝕜 E) (toEuclidean 𝕜 E).injective

/-- The inner product of the Hilbert tensor product: the pull-back of the Euclidean inner product
along the coordinates in the product of the standard orthonormal bases. Characterized
basis-free by `inner_tprod`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace 𝕜 (HilbertTensor 𝕜 E) :=
  InnerProductSpace.induced (toEuclidean 𝕜 E)

end Inner

instance instFiniteDimensional : FiniteDimensional 𝕜 (HilbertTensor 𝕜 E) :=
  Module.Finite.of_basis (stdBasis 𝕜 E)

instance instCompleteSpace : CompleteSpace (HilbertTensor 𝕜 E) := FiniteDimensional.completeSpace 𝕜 _

/-- **Characterization of the inner product**: `⟪⨂ₜ x, ⨂ₜ y⟫ = ∏ i, ⟪x i, y i⟫`. -/
theorem inner_tprod (x y : Π i, E i) :
    ⟪tprod 𝕜 x, tprod 𝕜 y⟫_𝕜 = ∏ i, ⟪x i, y i⟫_𝕜 := by
  classical
  change ⟪toEuclidean 𝕜 E (tprod 𝕜 x), toEuclidean 𝕜 E (tprod 𝕜 y)⟫_𝕜 = _
  rw [PiLp.inner_apply]
  simp only [toEuclidean_apply, stdBasis_repr_tprod, RCLike.inner_apply', map_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => (starRingEnd 𝕜) ⟪stdOrthonormalBasis 𝕜 (E i) k, x i⟫_𝕜 *
    ⟪stdOrthonormalBasis 𝕜 (E i) k, y i⟫_𝕜)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp_rw [inner_conj_symm]
  exact (stdOrthonormalBasis 𝕜 (E i)).sum_inner_mul_inner (x i) (y i)

theorem norm_tprod (x : Π i, E i) : ‖tprod 𝕜 x‖ = ∏ i, ‖x i‖ := by
  have h : ((‖tprod 𝕜 x‖ : ℝ) : 𝕜) ^ 2 = ((∏ i, ‖x i‖ : ℝ) : 𝕜) ^ 2 := by
    rw [← inner_self_eq_norm_sq_to_K, inner_tprod, RCLike.ofReal_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => inner_self_eq_norm_sq_to_K (x i)
  rw [← RCLike.ofReal_pow, ← RCLike.ofReal_pow, RCLike.ofReal_inj] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)).mp h

/-- **Uniqueness**: the inner product is the only sesquilinear form taking the value
`∏ i, ⟪x i, y i⟫` on pure tensors. So the choice of `stdBasis` in its construction does not
matter. -/
theorem eq_innerₛₗ_of_tprod (B : HilbertTensor 𝕜 E →ₗ⋆[𝕜] HilbertTensor 𝕜 E →ₗ[𝕜] 𝕜)
    (hB : ∀ x y : Π i, E i, B (tprod 𝕜 x) (tprod 𝕜 y) = ∏ i, ⟪x i, y i⟫_𝕜) :
    B = innerₛₗ 𝕜 := by
  refine LinearMap.ext fun z => LinearMap.ext fun w => ?_
  induction z using HilbertTensor.induction_on with
  | smul_tprod r x =>
    induction w using HilbertTensor.induction_on with
    | smul_tprod s y =>
      simp only [map_smulₛₗ, LinearMap.smul_apply, innerₛₗ_apply_apply, hB, inner_tprod,
        smul_eq_mul]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']

end HilbertTensor

section MapCLM

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
  [∀ i, FiniteDimensional 𝕜 (E i)]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
  [∀ i, FiniteDimensional 𝕜 (F i)]
  {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
  [∀ i, FiniteDimensional 𝕜 (G i)]

open HilbertTensor

/-- The adjoint of `⨂ f i` is `⨂ (f i)†`. -/
theorem adjoint_mapCLM [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (f : ∀ i, E i →L[𝕜] F i) :
    ContinuousLinearMap.adjoint (mapCLM f) = mapCLM fun i => ContinuousLinearMap.adjoint (f i) :=
  mapCLM_adjoint f

/-- `Tr (⨂ f i) = ∏ i, Tr (f i)` (AxQMLib `PiTensorProduct.mapCLM_trace`). -/
theorem trace_mapCLM (f : ∀ i, E i →L[𝕜] E i) :
    LinearMap.trace 𝕜 (⨂[𝕜] i, E i) (mapCLM f).toLinearMap =
      ∏ i, LinearMap.trace 𝕜 (E i) (f i).toLinearMap :=
  mapCLM_trace f

end MapCLM

end PiTensorProduct

namespace ContinuousLinearMap

open PiTensorProduct PiTensorProduct.HilbertTensor

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]

/-- The tensor product of positive operators is positive. -/
theorem IsPositive.mapCLM {f : ∀ i, E i →L[ℂ] E i} (hf : ∀ i, (f i).IsPositive) :
    (PiTensorProduct.mapCLM f).IsPositive := by
  have : ∀ i, CompleteSpace (E i) := fun i => FiniteDimensional.completeSpace ℂ (E i)
  choose B hB using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (nonneg_iff_isPositive.mpr (hf i))
  have : PiTensorProduct.mapCLM f =
      adjoint (PiTensorProduct.mapCLM B) ∘L PiTensorProduct.mapCLM B := by
    rw [adjoint_mapCLM B, ← mapCLM_comp]
    exact congrArg PiTensorProduct.mapCLM (funext hB)
  rw [this]
  exact isPositive_adjoint_comp_self _

/-- The tensor product of density operators is a density operator. -/
theorem IsDensityOp.mapCLM {ρ : ∀ i, E i →L[ℂ] E i} (hρ : ∀ i, (ρ i).IsDensityOp) :
    (PiTensorProduct.mapCLM ρ).IsDensityOp where
  left := IsPositive.mapCLM fun i => (hρ i).isPositive
  right := by
    rw [trace_mapCLM]
    exact Finset.prod_eq_one fun i _ => (hρ i).trace_eq_one

end ContinuousLinearMap
