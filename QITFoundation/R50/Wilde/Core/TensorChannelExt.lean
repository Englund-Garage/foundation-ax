import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.TraceNorm
import ToMathlib.Analysis.InnerProductSpace.TraceNorm
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import QITFoundation.Mathlib.TraceNormTensor
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.TensorProductMapLSpan
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.Contraction

/-!
# Superoperator extensionality on product states

Two `ℂ`-linear maps on the operators of a composite system `S ⊗ T` that agree on every product
density operator `ρ.op ⊗ σ.op` (`ρ : State S`, `σ : State T`) are equal
(`superoperator_ext_of_forall_tmul`).

Route: (i) the density operators of a system span all of its operators (`span_range_state_op`):
every operator is `ℜA + i ℑA` with self-adjoint parts, every self-adjoint operator is a difference
of positive ones (Jordan decomposition `IsSelfAdjoint.jordanDecomposition`, N&C Exercise 9.7), and
every positive operator is a nonnegative multiple of a state (`exists_state_op_of_isPositive`);
(ii) by bilinearity of `TensorProduct.mapL`, agreement on `ρ.op ⊗ σ.op` extends to all `mapL A B`;
(iii) the product operators `mapL A B` span the operators of `S ⊗ T`
(`TensorProduct.span_range_mapL_eq_top`).

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Core/TensorChannelExt.lean` (Apache-2.0).
-/

open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace Wilde.Core

open AxQM

section Span

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A positive operator with zero trace is zero (its trace norm is `re tr`). -/
theorem ContinuousLinearMap.IsPositive.eq_zero_of_re_trace_eq_zero' {A : E →L[ℂ] E}
    (hA : A.IsPositive) (h : RCLike.re (LinearMap.trace ℂ E (A : E →ₗ[ℂ] E)) = 0) : A = 0 :=
  _root_.ContinuousLinearMap.traceNorm_eq_zero_iff.mp
    (by rw [_root_.ContinuousLinearMap.traceNorm_eq_re_trace_of_isPositive hA, h])

omit [FiniteDimensional ℂ E] in
/-- The trace of a positive operator is a nonnegative real: `tr A = ((re tr A : ℝ) : ℂ)` with
`0 ≤ re tr A`. -/
theorem ContinuousLinearMap.IsPositive.trace_eq_ofReal_re {A : E →L[ℂ] E} (hA : A.IsPositive) :
    LinearMap.trace ℂ E (A : E →ₗ[ℂ] E) = ((RCLike.re (LinearMap.trace ℂ E (A : E →ₗ[ℂ] E)) : ℝ) : ℂ)
      ∧ 0 ≤ RCLike.re (LinearMap.trace ℂ E (A : E →ₗ[ℂ] E)) := by
  have h0 : 0 ≤ LinearMap.trace ℂ E (A : E →ₗ[ℂ] E) := hA.toLinearMap.trace_nonneg
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h0
  exact ⟨Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact him.symm), hre⟩

end Span

variable {S T : QSystem}

/-- **Every nonzero positive operator is a positive multiple of a density operator.** -/
theorem exists_state_op_of_isPositive {A : S.space →L[ℂ] S.space} (hA : A.IsPositive) :
    A = 0 ∨ ∃ (c : ℝ) (ρ : State S), 0 < c ∧ A = (c : ℂ) • ρ.op := by
  obtain ⟨htr, hre⟩ := ContinuousLinearMap.IsPositive.trace_eq_ofReal_re hA
  set t : ℝ := RCLike.re (LinearMap.trace ℂ S.space (A : S.space →ₗ[ℂ] S.space)) with ht
  by_cases h0 : t = 0
  · exact Or.inl (ContinuousLinearMap.IsPositive.eq_zero_of_re_trace_eq_zero' hA h0)
  · have htpos : 0 < t := lt_of_le_of_ne hre (Ne.symm h0)
    have hinv : (0 : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hre)
    refine Or.inr ⟨t, ⟨((t⁻¹ : ℝ) : ℂ) • A, ⟨hA.smul_of_nonneg hinv, ?_⟩⟩, htpos, ?_⟩
    · -- unit trace
      change LinearMap.trace ℂ S.space
        ((((t⁻¹ : ℝ) : ℂ) • A : S.space →L[ℂ] S.space) : S.space →ₗ[ℂ] S.space) = 1
      rw [ContinuousLinearMap.toLinearMap_smul, map_smul, htr, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h0, Complex.ofReal_one]
    · change A = (t : ℂ) • (((t⁻¹ : ℝ) : ℂ) • A)
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]

/-- **The density operators of `S` span all operators of `S`.** -/
theorem span_range_state_op :
    Submodule.span ℂ (Set.range fun ρ : State S => ρ.op) = ⊤ := by
  set V := Submodule.span ℂ (Set.range fun ρ : State S => ρ.op) with hV
  -- positive operators lie in `V`
  have hpos : ∀ A : S.space →L[ℂ] S.space, A.IsPositive → A ∈ V := by
    intro A hA
    rcases exists_state_op_of_isPositive hA with h0 | ⟨c, ρ, -, rfl⟩
    · rw [h0]; exact V.zero_mem
    · exact V.smul_mem _ (Submodule.subset_span ⟨ρ, rfl⟩)
  -- self-adjoint operators lie in `V` (Jordan decomposition `A = A⁺ − A⁻`)
  have hsa : ∀ A : S.space →L[ℂ] S.space, IsSelfAdjoint A → A ∈ V := by
    intro A hA
    obtain ⟨hAeq, hApos, hAneg, -⟩ := IsSelfAdjoint.jordanDecomposition A hA
    rw [hAeq]
    exact V.sub_mem (hpos _ (ContinuousLinearMap.nonneg_iff_isPositive.mp hApos))
      (hpos _ (ContinuousLinearMap.nonneg_iff_isPositive.mp hAneg))
  -- every operator is `ℜA + i ℑA`
  rw [eq_top_iff]
  intro A _
  rw [← realPart_add_I_smul_imaginaryPart A]
  exact V.add_mem (hsa _ (realPart A).property) (V.smul_mem _ (hsa _ (imaginaryPart A).property))

/-- **Superoperator extensionality on product states, general codomain**: two `ℂ`-linear maps out
of the operators of `S ⊗ T` that agree on every `ρ.op ⊗ σ.op` are equal, whatever `ℂ`-module they
land in. The codomain is only used through `map_zero` / `map_add` / `map_smul` under a
`Submodule.span_induction` on the source. -/
theorem superoperator_ext_of_forall_tmul' {M : Type*} [AddCommGroup M] [Module ℂ M]
    {Φ Ψ : ((S ⊗ T).space →L[ℂ] (S ⊗ T).space) →ₗ[ℂ] M}
    (h : ∀ (ρ : State S) (σ : State T),
      Φ (TensorProduct.mapL ρ.op σ.op) = Ψ (TensorProduct.mapL ρ.op σ.op)) :
    Φ = Ψ := by
  -- Step 1: agreement on `mapL A σ.op` for every operator `A` (linearity in the left slot).
  have h1 : ∀ (A : S.space →L[ℂ] S.space) (σ : State T),
      Φ (TensorProduct.mapL A σ.op) = Ψ (TensorProduct.mapL A σ.op) := by
    intro A σ
    have hA : A ∈ Submodule.span ℂ (Set.range fun ρ : State S => ρ.op) := by
      rw [span_range_state_op]; trivial
    induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨ρ, rfl⟩ := hx; exact h ρ σ
    | zero =>
      have e : (TensorProduct.mapL (0 : S.space →L[ℂ] S.space) σ.op :
          (S ⊗ T).space →L[ℂ] (S ⊗ T).space) = 0 :=
        TensorProduct.mapL_zero_left _
      rw [e]; exact (map_zero Φ).trans (map_zero Ψ).symm
    | add x y _ _ hx hy =>
      have e : (TensorProduct.mapL (x + y) σ.op : (S ⊗ T).space →L[ℂ] (S ⊗ T).space)
          = TensorProduct.mapL x σ.op + TensorProduct.mapL y σ.op :=
        TensorProduct.mapL_add_left _ _ _
      rw [e]; exact (map_add Φ _ _).trans (by rw [hx, hy]; exact (map_add Ψ _ _).symm)
    | smul c x _ hx =>
      have e : (TensorProduct.mapL (c • x) σ.op : (S ⊗ T).space →L[ℂ] (S ⊗ T).space)
          = c • TensorProduct.mapL x σ.op := TensorProduct.mapL_smul_left _ _ _
      rw [e]; exact (map_smul Φ c _).trans (by rw [hx]; exact (map_smul Ψ c _).symm)
  -- Step 2: agreement on `mapL A B` for all operators (linearity in the right slot).
  have h2 : ∀ (A : S.space →L[ℂ] S.space) (B : T.space →L[ℂ] T.space),
      Φ (TensorProduct.mapL A B) = Ψ (TensorProduct.mapL A B) := by
    intro A B
    have hB : B ∈ Submodule.span ℂ (Set.range fun σ : State T => σ.op) := by
      rw [span_range_state_op]; trivial
    induction hB using Submodule.span_induction with
    | mem x hx => obtain ⟨σ, rfl⟩ := hx; exact h1 A σ
    | zero =>
      have e : (TensorProduct.mapL A (0 : T.space →L[ℂ] T.space) :
          (S ⊗ T).space →L[ℂ] (S ⊗ T).space) = 0 :=
        TensorProduct.mapL_zero_right _
      rw [e]; exact (map_zero Φ).trans (map_zero Ψ).symm
    | add x y _ _ hx hy =>
      have e : (TensorProduct.mapL A (x + y) : (S ⊗ T).space →L[ℂ] (S ⊗ T).space)
          = TensorProduct.mapL A x + TensorProduct.mapL A y :=
        TensorProduct.mapL_add_right _ _ _
      rw [e]; exact (map_add Φ _ _).trans (by rw [hx, hy]; exact (map_add Ψ _ _).symm)
    | smul c x _ hx =>
      have e : (TensorProduct.mapL A (c • x) : (S ⊗ T).space →L[ℂ] (S ⊗ T).space)
          = c • TensorProduct.mapL A x := TensorProduct.mapL_smul_right _ _ _
      rw [e]; exact (map_smul Φ c _).trans (by rw [hx]; exact (map_smul Ψ c _).symm)
  -- Step 3: the product operators span everything.
  apply LinearMap.ext
  intro X
  have hX : X ∈ Submodule.span ℂ
      (Set.range fun AB : (S.space →L[ℂ] S.space) × (T.space →L[ℂ] T.space) =>
        (TensorProduct.mapL AB.1 AB.2 : (S ⊗ T).space →L[ℂ] (S ⊗ T).space)) := by
    rw [show Submodule.span ℂ
        (Set.range fun AB : (S.space →L[ℂ] S.space) × (T.space →L[ℂ] T.space) =>
          (TensorProduct.mapL AB.1 AB.2 : (S ⊗ T).space →L[ℂ] (S ⊗ T).space)) = ⊤ from
        TensorProduct.span_range_mapL_eq_top]
    trivial
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨⟨A, B⟩, rfl⟩ := hx; exact h2 A B
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- **Superoperator extensionality on product states**: two `ℂ`-linear maps on the operators of
`S ⊗ T` that agree on every `ρ.op ⊗ σ.op` are equal. The endomorphism instance of
`superoperator_ext_of_forall_tmul'`. -/
theorem superoperator_ext_of_forall_tmul
    {Φ Ψ : ((S ⊗ T).space →L[ℂ] (S ⊗ T).space) →ₗ[ℂ] ((S ⊗ T).space →L[ℂ] (S ⊗ T).space)}
    (h : ∀ (ρ : State S) (σ : State T),
      Φ (TensorProduct.mapL ρ.op σ.op) = Ψ (TensorProduct.mapL ρ.op σ.op)) :
    Φ = Ψ :=
  superoperator_ext_of_forall_tmul' h

end Wilde.Core
