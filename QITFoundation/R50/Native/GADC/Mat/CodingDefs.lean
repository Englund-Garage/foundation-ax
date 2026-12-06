/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer: achievability: matrix-level codes, achievable rates (bits, as in
the reference), phase-coded product states, projections, trace monotonicity, sequential union bound.
Closely adapted from openai/math `OAI.InformationTheory.AmplitudeDamping.Model` (Copyright OpenAI, Apache-2.0,
commit 1581d4cb); see NOTICE. -/
import QITFoundation.R50.Native.GADC.Mat.EntropyContinuity

noncomputable section

universe u u_1

open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open Matrix Filter

namespace Native.GADC.Mat

/-- All finite ensembles, without any product or purity restriction. -/
structure Ensemble (n : ℕ) where
  size : ℕ
  weight : Fin size → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  weight_sum : ∑ a, weight a = 1
  signal : Fin size → QMatrix n
  signal_state : ∀ a, IsState (signal a)

def ensembleValue (γ ν : ℝ) {n : ℕ} (E : Ensemble n) : ℝ :=
  (entropy (∑ a, (E.weight a : ℂ) • channel γ ν n (E.signal a)) -
    ∑ a, E.weight a * entropy (channel γ ν n (E.signal a))) / Real.log 2


/-- An unrestricted n-use quantum code with one collective output POVM. -/
structure Code (n : ℕ) where
  messages : ℕ
  messages_pos : 0 < messages
  encoding : Fin messages → QMatrix n
  encoding_state : ∀ a, IsState (encoding a)
  decoding : Fin messages → QMatrix n
  decoding_pos : ∀ a, (decoding a).PosSemidef
  decoding_sum : ∑ a, decoding a = 1

def averageError (γ ν : ℝ) {n : ℕ} (C : Code n) : ℝ :=
  1 - (∑ a, (Matrix.trace (C.decoding a * channel γ ν n (C.encoding a))).re) /
    (C.messages : ℝ)

/-- The liminf rate condition written as its eventual lower-bound characterization.
There is no preshared entanglement, feedback, or restriction on encodings/decoding. -/
def Achievable (γ ν R : ℝ) : Prop :=
  ∃ C : (n : ℕ) → Code n,
    Tendsto (fun n ↦ averageError γ ν (C n)) atTop (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      R - ε ≤ Real.log ((C n).messages : ℝ) / Real.log 2 / (n : ℝ)



def phaseSignal (p : ℝ) (s b : Fin 2) : ℂ :=
  if b = 0 then (Real.sqrt (1 - p) : ℂ)
  else if s = 0 then (Real.sqrt p : ℂ) else -(Real.sqrt p : ℂ)

def phaseProduct (p : ℝ) {n : ℕ} (s : Basis n) (i : Basis n) : ℂ :=
  ∏ k, phaseSignal p (s k) (i k)

def phaseState (p : ℝ) {n : ℕ} (s : Basis n) : QMatrix n :=
  fun i j ↦ phaseProduct p s i * star (phaseProduct p s j)

/-- Holevo value of the explicit 2^n equiprobable product signals. -/
def phaseValue (γ ν p : ℝ) (n : ℕ) : ℝ :=
  (entropy (∑ s : Basis n, (((2 : ℝ) ^ n)⁻¹ : ℂ) • channel γ ν n (phaseState p s)) -
    ∑ s : Basis n, ((2 : ℝ) ^ n)⁻¹ * entropy (channel γ ν n (phaseState p s))) /
    Real.log 2


section
variable {ι : Type u_1} [Fintype ι] [DecidableEq ι]

theorem trace_product_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  let L := spectralFactor hB
  have hL : L*Lᴴ=B := spectralFactor_gram hB
  have h := (hA.conjTranspose_mul_mul_same L).trace_nonneg
  rw [Matrix.trace_mul_cycle] at h
  rw [hL] at h
  simpa only [Matrix.trace_mul_comm B A] using (Complex.nonneg_iff.mp h).1

theorem trace_product_mono {P A B : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (hAB : (B-A).PosSemidef) : (P*A).trace.re ≤ (P*B).trace.re := by
  have h := trace_product_nonneg hP hAB
  simpa only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,sub_nonneg] using h

theorem IsState.le_one {A : Matrix ι ι ℂ} (hA : IsState A) : (1-A).PosSemidef := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let l := hA.1.isHermitian.eigenvalues
  have hl : ∀ i, l i ≤ 1 := by
    intro i
    rw [← spectral_weights_sum hA]
    exact Finset.single_le_sum (fun j _ ↦ hA.1.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hd : (Matrix.diagonal (fun i ↦ ((1-l i:ℝ):ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ ((1-l i:ℝ):ℂ)
    exact_mod_cast sub_nonneg.mpr (hl i)
  have he : 1-A=U.val*Matrix.diagonal (fun i ↦ ((1-l i:ℝ):ℂ))*U.valᴴ := by
    have hs := hA.1.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hd' : Matrix.diagonal (fun i ↦ ((1-l i:ℝ):ℂ))=1-Matrix.diagonal (fun i ↦ (l i:ℂ)) := by
      ext i j
      by_cases h : i=j <;> simp [h]
    rw [hd',Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    have hu : U.val*U.valᴴ=1 := by
      change U.val*star U.val=1
      exact Unitary.mul_star_self_of_mem U.prop
    rw [hu]
    exact congrArg (fun M ↦ 1-M) hs
  rw [he]
  exact hd.mul_mul_conjTranspose_same _

theorem state_measurement_prob_le_trace {A D : Matrix ι ι ℂ} (hA : IsState A)
    (hD : D.PosSemidef) : (D*A).trace.re ≤ D.trace.re := by
  simpa only [Matrix.mul_one] using trace_product_mono hD hA.le_one



end

/-- The elementary sequential-projector union bound. -/
theorem sequential_union_bound {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ℕ → E → E) (hP : ∀ i x y, ⟪P i x, y-P i y⟫_ℝ = 0)
    (u : ℕ → E) (hu : ∀ i, u (i+1)=P i (u i)) (n : ℕ) :
    ‖u 0‖^2-‖u n‖^2 ≤ 4 * ∑ i ∈ Finset.range n, ‖u 0-P i (u 0)‖^2 := by
  let d : ℕ → E := fun i ↦ u i-u (i+1)
  have hi (i : ℕ) : ⟪P i (u 0), d i⟫_ℝ=0 := by
    dsimp [d]; rw [hu]; exact hP i _ _
  have hd (i : ℕ) : ‖d i‖^2=‖u i‖^2-‖u (i+1)‖^2 := by
    have horth : ⟪u (i+1),d i⟫_ℝ=0 := by dsimp only [d]; rw [hu]; exact hP i _ _
    have he : u i=u (i+1)+d i := by dsimp [d]; abel
    rw [he,norm_add_sq_real,horth]
    ring
  have hsum : (∑ i ∈ Finset.range n, ‖d i‖^2) = ‖u 0‖^2-‖u n‖^2 := by
    simp_rw [hd]
    exact Finset.sum_range_sub' (fun i ↦ ‖u i‖^2) n
  have hdsum : (∑ i ∈ Finset.range n, d i)=u 0-u n :=
    Finset.sum_range_sub' u n
  have hin : ⟪u 0,u 0-u n⟫_ℝ = ∑ i ∈ Finset.range n, ⟪u 0-P i (u 0),d i⟫_ℝ := by
    rw [← hdsum,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inner_sub_left,hi,sub_zero]
  let a : ℝ := ∑ i ∈ Finset.range n, ‖u 0-P i (u 0)‖*‖d i‖
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hia : ⟪u 0,u 0-u n⟫_ℝ ≤ a := by
    rw [hin]
    exact Finset.sum_le_sum (fun i _ ↦ real_inner_le_norm _ _)
  have henergy : ‖u 0‖^2-‖u n‖^2 ≤ 2*a := by
    have he := norm_sub_sq_real (u 0) (u n)
    have hh : ⟪u 0,u 0-u n⟫_ℝ = ‖u 0‖^2-⟪u 0,u n⟫_ℝ := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖u 0-u n‖]
  have hc : a^2 ≤ (∑ i ∈ Finset.range n, ‖u 0-P i (u 0)‖^2)*
      (‖u 0‖^2-‖u n‖^2) := by
    rw [← hsum]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) _ _
  have hS0 : 0 ≤ ‖u 0‖^2-‖u n‖^2 := by
    rw [← hsum]; exact Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  by_cases hS : ‖u 0‖^2-‖u n‖^2=0
  · rw [hS]; positivity
  · have hSpos : 0 < ‖u 0‖^2-‖u n‖^2 := lt_of_le_of_ne hS0 (Ne.symm hS)
    have hsquare : (‖u 0‖^2-‖u n‖^2)^2 ≤ 4*a^2 := by nlinarith
    nlinarith



end Native.GADC.Mat
