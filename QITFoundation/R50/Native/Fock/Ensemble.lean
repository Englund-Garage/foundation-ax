/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock layer F: ensemble operators sum_i |v_i><v_i|, positivity, entries, trace in any Hilbert basis, positive square-root ensembles.
Closely adapted from openai/math `OAI.InformationTheory.PhotonNumber.Gibbs` (Copyright OpenAI, Apache-2.0,
commit 1581d4cb); see NOTICE. -/
import Mathlib

namespace Native.Fock

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory
open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate

namespace TraceEnsemble

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

def positiveRoot (T : E →L[ℂ] E) : E →L[ℂ] E := CFC.sqrt T

def operator (v : I → E) : E →L[ℂ] E :=
  ∑' i, InnerProductSpace.rankOne ℂ (v i) (v i)

theorem summable_rankOne {v : I → E} (hv : Summable (fun i => ‖v i‖^2)) :
    Summable (fun i => InnerProductSpace.rankOne ℂ (v i) (v i)) := by
  apply Summable.of_norm
  simpa only [InnerProductSpace.norm_rankOne, pow_two] using hv

theorem hasSum_rankOne {v : I → E} (hv : Summable (fun i => ‖v i‖^2)) :
    HasSum (fun i => InnerProductSpace.rankOne ℂ (v i) (v i)) (operator v) :=
  (summable_rankOne hv).hasSum

theorem positive {v : I → E} (_hv : Summable (fun i => ‖v i‖^2)) :
    (operator v).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  exact tsum_nonneg (fun i => ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (InnerProductSpace.isPositive_rankOne_self (v i)))

theorem hasSum_entry {v : I → E} (hv : Summable (fun i => ‖v i‖^2)) (x y : E) :
    HasSum (fun i => inner ℂ x (v i) * inner ℂ (v i) y)
      (inner ℂ x (operator v y)) := by
  convert! ((hasSum_rankOne hv).mapL (ContinuousLinearMap.apply ℂ E y)).mapL (innerSL ℂ x) using 1
  ext i
  simp [InnerProductSpace.rankOne_apply, mul_comm]

theorem hasSum_quadratic {v : I → E} (hv : Summable (fun i => ‖v i‖^2)) (x : E) :
    HasSum (fun i => ‖inner ℂ x (v i)‖^2) (inner ℂ x (operator v x)).re := by
  convert! (hasSum_entry hv x x).mapL Complex.reCLM using 1
  ext i
  rw [← inner_conj_symm (v i) x, Complex.mul_conj]
  simp only [Complex.reCLM_apply, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

omit [CompleteSpace E] in
theorem basis_hasSum_norm_sq (b : HilbertBasis J ℂ E) (x : E) :
    HasSum (fun j => ‖inner ℂ (b j) x‖^2) (‖x‖^2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert! h using 1
  · ext j
    simp only [Complex.reCLM_apply]
    conv_rhs => rw [← inner_conj_symm x (b j), Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · simp [← Complex.ofReal_pow]

theorem trace {v : I → E} {t : ℝ} (hv : HasSum (fun i => ‖v i‖^2) t)
    (b : HilbertBasis J ℂ E) :
    HasSum (fun j => (inner ℂ (b j) (operator v (b j))).re) t := by
  have hparse (i : I) : (∑' j, ‖inner ℂ (b j) (v i)‖^2) = ‖v i‖^2 :=
    (basis_hasSum_norm_sq b (v i)).tsum_eq
  have hd : Summable (fun a : I × J => ‖inner ℂ (b a.2) (v a.1)‖^2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun i => (basis_hasSum_norm_sq b (v i)).summable, ?_⟩
    simpa only [hparse] using hv.summable
  have he : (∑' j, ∑' i, ‖inner ℂ (b j) (v i)‖^2) = t := by
    calc
      _ = ∑' i, ∑' j, ‖inner ℂ (b j) (v i)‖^2 :=
        Summable.tsum_comm (f := fun i j => ‖inner ℂ (b j) (v i)‖^2) hd
      _ = t := by simpa only [hparse] using hv.tsum_eq
  have hquad (j : J) : (∑' i, ‖inner ℂ (b j) (v i)‖^2) =
      (inner ℂ (b j) (operator v (b j))).re := (hasSum_quadratic hv.summable (b j)).tsum_eq
  have hh : Summable (fun j => ∑' i, ‖inner ℂ (b j) (v i)‖^2) := hd.prod_symm.prod
  exact he ▸ (by simpa only [hquad] using hh.hasSum)

theorem operator_ext {v w : I → E}
    (hv : Summable (fun i => ‖v i‖^2)) (hw : Summable (fun i => ‖w i‖^2))
    (h : ∀ x y, ∑' i, inner ℂ x (v i)*inner ℂ (v i) y =
      ∑' i, inner ℂ x (w i)*inner ℂ (w i) y) : operator v = operator w := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [← (hasSum_entry hv x y).tsum_eq, ← (hasSum_entry hw x y).tsum_eq]
  exact h x y

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I J : Type*}

omit [CompleteSpace E] in
theorem summable_entry_norm {v : I → E} (hv : Summable (fun i => ‖v i‖^2)) (x y : E) :
    Summable (fun i => ‖inner ℂ x (v i)*inner ℂ (v i) y‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hv.mul_left (‖x‖*‖y‖))
  intro i
  calc
    _ = ‖inner ℂ x (v i)‖*‖inner ℂ (v i) y‖ := norm_mul _ _
    _ ≤ (‖x‖*‖v i‖)*(‖v i‖*‖y‖) :=
      mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
    _ = (‖x‖*‖y‖)*‖v i‖^2 := by ring

theorem sqrt_quadratic {T : E →L[ℂ] E} (hp : T.IsPositive) (x : E) :
    (inner ℂ x (T x)).re = ‖positiveRoot T x‖^2 := by
  change (inner ℂ x (T x)).re = ‖CFC.sqrt T x‖^2
  have hn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hp
  have hs (x y : E) : inner ℂ (CFC.sqrt T x) y = inner ℂ x (CFC.sqrt T y) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric x y
  have he : CFC.sqrt T (CFC.sqrt T x) = T x := by
    simpa [pow_two] using congrArg (fun A : E →L[ℂ] E => A x) (CFC.sq_sqrt T hn)
  rw [← he, ← hs]
  simp [← Complex.ofReal_pow]

theorem sqrt_ensemble (b : HilbertBasis I ℂ E) {T : E →L[ℂ] E}
    (hp : T.IsPositive) (ht : Summable (fun i => (inner ℂ (b i) (T (b i))).re)) :
    operator (fun i => positiveRoot T (b i)) = T := by
  have hv : Summable (fun i => ‖CFC.sqrt T (b i)‖^2) := by
    simpa only [sqrt_quadratic hp, positiveRoot] using ht
  have hn : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hp
  have hs (x y : E) : inner ℂ (CFC.sqrt T x) y = inner ℂ x (CFC.sqrt T y) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).isSymmetric x y
  ext y
  apply ext_inner_left ℂ
  intro x
  have he : inner ℂ (CFC.sqrt T x) (CFC.sqrt T y) = inner ℂ x (T y) := by
    rw [hs]
    congr 1
    simpa [pow_two] using congrArg (fun A : E →L[ℂ] E => A y) (CFC.sq_sqrt T hn)
  have hh := b.hasSum_inner_mul_inner (CFC.sqrt T x) (CFC.sqrt T y)
  have hrow (i : I) : inner ℂ x (CFC.sqrt T (b i)) * inner ℂ (CFC.sqrt T (b i)) y =
      inner ℂ (CFC.sqrt T x) (b i) * inner ℂ (b i) (CFC.sqrt T y) := by
    rw [hs, hs]
  exact (hasSum_entry hv x y).unique (by simpa only [← hrow, he] using hh)

omit [CompleteSpace E] in

theorem summable_expectation_norm {v : I → E} (hv : Summable (fun i => ‖v i‖^2))
    (Z : E →L[ℂ] E) : Summable (fun i => ‖inner ℂ (v i) (Z (v i))‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hv.mul_left ‖Z‖)
  intro i
  calc
    _ ≤ ‖v i‖*‖Z (v i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v i‖*(‖Z‖*‖v i‖) := mul_le_mul_of_nonneg_left (Z.le_opNorm _) (norm_nonneg _)
    _ = ‖Z‖*‖v i‖^2 := by ring

end TraceEnsemble

end

end Native.Fock
