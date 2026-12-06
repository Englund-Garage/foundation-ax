/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer, milestone G1: the one-shot Holevo information of the generalized
amplitude-damping channel. Native proof on QITFoundation definitions: qubit entropy as a function of
the determinant (Cayley–Hamilton + eigenbasis), the action of `gadcState` on populations/coherences
through the KSW Kraus form (G0), an upper bound via dephasing + Jensen (`convexOn_gdet_vfun`), and
a matching two-pure-state ensemble `{½, √(1-p)|0⟩ ± √p|1⟩}`. Literature: Khatri–Sharma–Wilde,
PRA 102, 012401 (2020), §VI; Wootters, PRL 80, 2245 (1998). -/
import QITFoundation.R50.Native.GADC.Basic
import QITFoundation.R50.Native.GADC.Scalar

/-!
# GADC one-shot χ

* `ent T i j = ⟨i|T|j⟩`, `pop ρ = ⟨1|ρ|1⟩`, `coh ρ = ⟨0|ρ|1⟩`, `qdet ρ = det ρ`.
* `entropy_eq_gdet`: `S(ρ) = gdet (det ρ)` for qubit states.
* `holevoChi_gadc_le`: every output ensemble has `χ ≤ objective(p̄)`.
* `holevoChi_gadc_psi`: the ensemble `{½, ψ₊; ½, ψ₋}` attains `objective p`.
* `channelHolevo_gadc_eq_sSup_objective`: `χ(𝒜_{γ,ν}) = sup_{p∈[0,1]} objective γ ν p`.
-/

open AxQM Wilde.Ch21 ContinuousLinearMap Real Set
open scoped InnerProductSpace ComplexConjugate ComplexOrder

noncomputable section
namespace Native.GADC

def ent (T : qubit.space →L[ℂ] qubit.space) (i j : Fin 2) : ℂ := ⟪qb i, T (qb j)⟫_ℂ

theorem ent_toQ (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : ent (toQ M) i j = M i j := by
  have e : ((toQ M : qubit.space →L[ℂ] qubit.space) : qubit.space →ₗ[ℂ] qubit.space) =
      Matrix.toLin qb.toBasis qb.toBasis M := by
    show ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) M) :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  have h : LinearMap.toMatrix qb.toBasis qb.toBasis
      ((toQ M : qubit.space →L[ℂ] qubit.space) : qubit.space →ₗ[ℂ] qubit.space) = M := by
    rw [e, LinearMap.toMatrix_toLin]
  conv_rhs => rw [← h]
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rfl

theorem ent_sum_smul {ι : Type*} [Fintype ι] (w : ι → ℝ) (T : ι → qubit.space →L[ℂ] qubit.space)
    (i j : Fin 2) : ent (∑ k, (w k : ℂ) • T k) i j = ∑ k, (w k : ℂ) * ent (T k) i j := by
  simp only [ent, sum_apply, smul_apply, inner_sum,
    inner_smul_right]

theorem ent_herm (ρ : State qubit) (i j : Fin 2) : ent ρ.op j i = conj (ent ρ.op i j) := by
  have hs := ρ.isDensity.isPositive.isSymmetric (qb j) (qb i)
  simp only [ContinuousLinearMap.coe_coe] at hs
  unfold ent
  rw [← hs, inner_conj_symm]

theorem ent_diag_nonneg (ρ : State qubit) (i : Fin 2) : 0 ≤ ent ρ.op i i :=
  ρ.isDensity.isPositive.inner_nonneg_right (qb i)

theorem ent_trace (ρ : State qubit) : ent ρ.op 0 0 + ent ρ.op 1 1 = 1 := by
  have h := ρ.isDensity.trace_eq_one
  rw [LinearMap.trace_eq_sum_inner _ qb, Fin.sum_univ_two] at h
  exact h

/-- Excited-state population `⟨1|ρ|1⟩`. -/
def pop (ρ : State qubit) : ℝ := (ent ρ.op 1 1).re

/-- Coherence `⟨0|ρ|1⟩`. -/
def coh (ρ : State qubit) : ℂ := ent ρ.op 0 1

theorem ent_one_one (ρ : State qubit) : ent ρ.op 1 1 = (pop ρ : ℂ) := by
  have h := (Complex.nonneg_iff.1 (ent_diag_nonneg ρ 1)).2
  apply Complex.ext <;> simp [pop, h]

theorem ent_zero_zero (ρ : State qubit) : ent ρ.op 0 0 = 1 - (pop ρ : ℂ) := by
  rw [← ent_one_one]; linear_combination ent_trace ρ

theorem pop_mem (ρ : State qubit) : 0 ≤ pop ρ ∧ pop ρ ≤ 1 := by
  have h1 := (Complex.nonneg_iff.1 (ent_diag_nonneg ρ 1)).1
  have h0 := (Complex.nonneg_iff.1 (ent_diag_nonneg ρ 0)).1
  rw [ent_zero_zero] at h0
  simp at h0
  exact ⟨h1, by linarith⟩

/-- Determinant of the qubit density matrix in the form `p(1-p) - |c|²`. -/
def qdet (ρ : State qubit) : ℝ := pop ρ * (1 - pop ρ) - Complex.normSq (coh ρ)

theorem finrank_qubit : Module.finrank ℂ qubit.space = 2 := by
  show Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2
  simp

/-- **Qubit entropy formula:** `S(ρ) = h₂((1 + √(1 - 4 det ρ))/2)`, with `det ρ ∈ [0, 1/4]`. -/
theorem entropy_eq_gdet (ρ : State qubit) :
    ρ.vonNeumannEntropy = gdet (qdet ρ) ∧ 0 ≤ qdet ρ ∧ qdet ρ ≤ 1 / 4 := by
  obtain ⟨M, hM⟩ : ∃ M, ρ.op = toQ M := ⟨toQ.symm ρ.op, by simp⟩
  have hE : ∀ i j, M i j = ent ρ.op i j := fun i j => by rw [hM, ent_toQ]
  set d : ℂ := M 0 0 * M 1 1 - M 0 1 * M 1 0 with hd
  have h00 : M 0 0 = 1 - M 1 1 := by rw [hE, hE, ent_zero_zero, ent_one_one]
  have hCH : M * M = M - d • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hd] <;> rw [h00] <;> ring
  have hop : ρ.op.comp ρ.op = ρ.op - d • 1 := by
    rw [hM, toQ_comp, hCH, map_sub, map_smul, map_one]
  have hs : (ρ.op : qubit.space →ₗ[ℂ] qubit.space).IsSymmetric :=
    ρ.isDensity.isPositive.isSymmetric
  set e := hs.eigenvectorBasis finrank_qubit
  set μ := hs.eigenvalues finrank_qubit
  have heig : ∀ i, ρ.op (e i) = (μ i : ℂ) • e i := fun i =>
    hs.apply_eigenvectorBasis finrank_qubit i
  obtain ⟨hμ0, hμs⟩ := ρ.isDensity.nonneg_and_sum_eq_one_of_eigenbasis (μ := μ) e heig
  rw [Fin.sum_univ_two] at hμs
  have hquad : (μ 0 : ℂ) ^ 2 - μ 0 + d = 0 := by
    have h1 := congrArg (fun T => T (e 0)) hop
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      smul_apply, one_apply_eq_self, heig, map_smul,
      smul_smul] at h1
    have hne : e 0 ≠ 0 := e.orthonormal.ne_zero 0
    have h2 : ((μ 0 : ℂ) ^ 2 - μ 0 + d) • e 0 = 0 := by
      rw [add_smul, sub_smul, sq, h1]; abel
    exact (smul_eq_zero.1 h2).resolve_right hne
  have hdμ : qdet ρ = μ 0 * (1 - μ 0) := by
    have hdq : d = (qdet ρ : ℂ) := by
      simp only [hd, hE, ent_zero_zero, ent_one_one, ent_herm ρ 0 1, qdet, coh]
      rw [Complex.mul_conj]; push_cast; ring
    have : (qdet ρ : ℂ) = ((μ 0 * (1 - μ 0) : ℝ) : ℂ) := by
      rw [← hdq]; push_cast; linear_combination hquad
    exact_mod_cast this
  have hμ1 : μ 1 = 1 - μ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show ρ.op.vonNeumannEntropy = _
    rw [ContinuousLinearMap.vonNeumannEntropy_eq_entropy_eigenvalues_of_finrank_eq hs finrank_qubit,
      Real.entropy_eq, Fin.sum_univ_two, hdμ, gdet_mul_one_sub,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    show (μ 0).negMulLog + (μ 1).negMulLog = _
    rw [hμ1]
  · rw [hdμ]; nlinarith [hμ0 0, hμ0 1]
  · rw [hdμ]; nlinarith [sq_nonneg (2 * μ 0 - 1)]

section action
variable {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
include hγ0 hγ1 hν0 hν1

theorem gadc_op_toQ (ρ : State qubit) (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : ρ.op = toQ M) :
    (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ).op =
      toQ (∑ i, krausMat γ ν i * M * star (krausMat γ ν i)) := by
  rw [gadcState_op_eq_kraus, krausSumₗ_apply, hM, kraus_eq_toQ]
  simp only [adjoint_toQ, toQ_comp, map_sum, mul_assoc]

theorem krausSum_mat_one_one (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i, krausMat γ ν i * M * star (krausMat γ ν i)) 1 1 =
      (1 - (ν : ℂ)) * (1 - γ) * M 1 1 + ν * M 1 1 + γ * ν * M 0 0 := by
  have hγ' : Real.sqrt (γ * (1 - ν)) = Real.sqrt γ * Real.sqrt (1 - ν) := Real.sqrt_mul hγ0 _
  have hγν : Real.sqrt (γ * ν) = Real.sqrt γ * Real.sqrt ν := Real.sqrt_mul hγ0 _
  have s1 : (Real.sqrt (1 - ν) : ℂ) ^ 2 = 1 - ν := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have s2 : (Real.sqrt ν : ℂ) ^ 2 = ν := by rw [← Complex.ofReal_pow, Real.sq_sqrt hν0]
  have s3 : (Real.sqrt (1 - γ) : ℂ) ^ 2 = 1 - γ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have s4 : (Real.sqrt γ : ℂ) ^ 2 = γ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hγ0]
  simp only [Matrix.sum_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, krausMat, Complex.star_def, Complex.conj_ofReal, hγ', hγν,
    Complex.ofReal_mul, Fin.isValue, map_zero, map_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add]
  ring_nf
  simp only [s1, s2, s3, s4]
  ring

omit hγ1 in
theorem krausSum_mat_zero_one (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i, krausMat γ ν i * M * star (krausMat γ ν i)) 0 1 = (Real.sqrt (1 - γ) : ℂ) * M 0 1 := by
  have hγ' : Real.sqrt (γ * (1 - ν)) = Real.sqrt γ * Real.sqrt (1 - ν) := Real.sqrt_mul hγ0 _
  have hγν : Real.sqrt (γ * ν) = Real.sqrt γ * Real.sqrt ν := Real.sqrt_mul hγ0 _
  have s1 : (Real.sqrt (1 - ν) : ℂ) ^ 2 = 1 - ν := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have s2 : (Real.sqrt ν : ℂ) ^ 2 = ν := by rw [← Complex.ofReal_pow, Real.sq_sqrt hν0]
  simp only [Matrix.sum_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, krausMat, Complex.star_def, Complex.conj_ofReal, hγ', hγν,
    Complex.ofReal_mul, Fin.isValue, map_zero, map_mul, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add]
  ring_nf
  simp only [s1, s2]
  ring

/-- The GADC acts on the excited population affinely: `p ↦ (1-γ)p + γν`. -/
theorem pop_gadc (ρ : State qubit) :
    pop (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ) = (1 - γ) * pop ρ + γ * ν := by
  obtain ⟨M, hM⟩ : ∃ M, ρ.op = toQ M := ⟨toQ.symm ρ.op, by simp⟩
  have hE : ∀ i j, M i j = ent ρ.op i j := fun i j => by rw [hM, ent_toQ]
  unfold pop
  rw [gadc_op_toQ hγ0 hγ1 hν0 hν1 ρ M hM, ent_toQ, krausSum_mat_one_one hγ0 hγ1 hν0 hν1, hE, hE,
    ent_zero_zero, ent_one_one]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- The GADC scales the coherence by `√(1-γ)`. -/
theorem coh_gadc (ρ : State qubit) :
    coh (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ) = (Real.sqrt (1 - γ) : ℂ) * coh ρ := by
  obtain ⟨M, hM⟩ : ∃ M, ρ.op = toQ M := ⟨toQ.symm ρ.op, by simp⟩
  unfold coh
  rw [gadc_op_toQ hγ0 hγ1 hν0 hν1 ρ M hM, ent_toQ, krausSum_mat_zero_one hγ0 hν0 hν1, hM,
    ent_toQ]

end action

/-! ### Mixtures -/

theorem pop_mix {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ρ : ι → State qubit) : pop (State.mix w hw hs ρ) = ∑ i, w i * pop (ρ i) := by
  unfold pop
  rw [State.mix_op, ent_sum_smul, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

theorem coh_mix {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ρ : ι → State qubit) : coh (State.mix w hw hs ρ) = ∑ i, (w i : ℂ) * coh (ρ i) := by
  unfold coh
  rw [State.mix_op, ent_sum_smul]

/-- `S(ρ) ≤ h₂(⟨1|ρ|1⟩)` (dephasing increases entropy, in qubit form). -/
theorem entropy_le_binEntropy_pop (ρ : State qubit) :
    ρ.vonNeumannEntropy ≤ Real.binEntropy (pop ρ) := by
  obtain ⟨hS, h0, h1⟩ := entropy_eq_gdet ρ
  obtain ⟨hp0, hp1⟩ := pop_mem ρ
  rw [hS, ← gdet_mul_one_sub]
  have hq : qdet ρ ≤ pop ρ * (1 - pop ρ) := by
    unfold qdet; linarith [Complex.normSq_nonneg (coh ρ)]
  exact gdet_monotoneOn ⟨h0, h1⟩ ⟨by nlinarith, by nlinarith [sq_nonneg (2 * pop ρ - 1)]⟩ hq

section bounds
variable {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
include hγ0 hγ1 hν0 hν1

theorem qdet_gadc (ρ : State qubit) :
    qdet (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ) =
      ((1 - γ) * pop ρ + γ * ν) * (1 - ((1 - γ) * pop ρ + γ * ν)) -
        (1 - γ) * Complex.normSq (coh ρ) := by
  unfold qdet
  rw [pop_gadc hγ0 hγ1 hν0 hν1, coh_gadc hγ0 hγ1 hν0 hν1, Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith)]

/-- Output entropy floor: `S(𝒜(ρ)) ≥ g(v(p))`, `p = ⟨1|ρ|1⟩`. -/
theorem gdet_vfun_le_entropy_gadc (ρ : State qubit) :
    gdet (vfun γ ν (pop ρ)) ≤ (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ).vonNeumannEntropy := by
  obtain ⟨hS, h0, h1⟩ := entropy_eq_gdet (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ)
  obtain ⟨hp0, hp1⟩ := pop_mem ρ
  obtain ⟨-, hin, -⟩ := entropy_eq_gdet ρ
  rw [hS]
  have hle : vfun γ ν (pop ρ) ≤ qdet (gadcState γ ν hγ0 hγ1 hν0 hν1 ρ) := by
    rw [qdet_gadc hγ0 hγ1 hν0 hν1, vfun_eq]
    unfold qdet at hin
    have : (1 - γ) * Complex.normSq (coh ρ) ≤ (1 - γ) * (pop ρ * (1 - pop ρ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  exact gdet_monotoneOn ⟨vfun_nonneg hγ0 hγ1 hν0 hν1 _, vfun_le_quarter hγ0 hγ1 hν0 hν1 hp0 hp1⟩
    ⟨h0, h1⟩ hle

omit hγ0 hγ1 hν0 hν1 in
theorem objective_eq (p : ℝ) :
    objective γ ν p = Real.binEntropy ((1 - γ) * p + γ * ν) - gdet (vfun γ ν p) := rfl

/-- **Upper bound:** every ensemble's output χ is at most the objective at its mean population. -/
theorem holevoChi_gadc_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (ρ : ι → State qubit) :
    State.holevoChi w hw hs (fun i => gadcState γ ν hγ0 hγ1 hν0 hν1 (ρ i)) ≤
      objective γ ν (∑ i, w i * pop (ρ i)) := by
  rw [State.holevoChi_def, objective_eq]
  have hmix := entropy_le_binEntropy_pop
    (State.mix w hw hs (fun i => gadcState γ ν hγ0 hγ1 hν0 hν1 (ρ i)))
  rw [pop_mix] at hmix
  simp only [pop_gadc hγ0 hγ1 hν0 hν1] at hmix
  have hsum : ∑ i, w i * ((1 - γ) * pop (ρ i) + γ * ν) =
      (1 - γ) * ∑ i, w i * pop (ρ i) + γ * ν := by
    calc ∑ i, w i * ((1 - γ) * pop (ρ i) + γ * ν)
        = (1 - γ) * ∑ i, w i * pop (ρ i) + (∑ i, w i) * (γ * ν) := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hs, one_mul]
  rw [hsum] at hmix
  have hJ := (convexOn_gdet_vfun hγ0 hγ1 hν0 hν1).map_sum_le (t := Finset.univ) (w := w)
    (p := fun i => pop (ρ i)) (fun i _ => hw i) hs (fun i _ => pop_mem (ρ i))
  simp only [smul_eq_mul] at hJ
  have hout : ∑ i, w i * gdet (vfun γ ν (pop (ρ i))) ≤
      ∑ i, w i * (gadcState γ ν hγ0 hγ1 hν0 hν1 (ρ i)).vonNeumannEntropy :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (gdet_vfun_le_entropy_gadc hγ0 hγ1 hν0 hν1 (ρ i)) (hw i)
  linarith

end bounds

theorem mean_pop_mem {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (ρ : ι → State qubit) :
    ∑ i, w i * pop (ρ i) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pop_mem (ρ i)).1, ?_⟩
  calc ∑ i, w i * pop (ρ i) ≤ ∑ i, w i * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pop_mem (ρ i)).2 (hw i)
    _ = 1 := by simp [hs]

/-! ### Pure-state lower bound -/

theorem qb_inner (i j : Fin 2) : ⟪qb i, qb j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 qb.orthonormal i j

theorem ent_rankOne (v : qubit.space) (i j : Fin 2) :
    ent (InnerProductSpace.rankOne ℂ v v) i j = ⟪qb i, v⟫_ℂ * conj ⟪qb j, v⟫_ℂ := by
  simp only [ent, InnerProductSpace.rankOne_apply, inner_smul_right, inner_conj_symm]
  ring

/-- `|ψ_σ⟩ = √(1-p)|0⟩ + σ√p|1⟩`. -/
def psiVec (p σ : ℝ) : qubit.space :=
  ((√(1 - p) : ℝ) : ℂ) • qb 0 + ((σ * √p : ℝ) : ℂ) • qb 1

theorem psiVec_zero (p σ : ℝ) : ⟪qb 0, psiVec p σ⟫_ℂ = ((√(1 - p) : ℝ) : ℂ) := by
  rw [psiVec, inner_add_right, inner_smul_right, inner_smul_right, qb_inner, qb_inner]
  simp

theorem psiVec_one (p σ : ℝ) : ⟪qb 1, psiVec p σ⟫_ℂ = ((σ * √p : ℝ) : ℂ) := by
  rw [psiVec, inner_add_right, inner_smul_right, inner_smul_right, qb_inner, qb_inner]
  simp

theorem norm_psiVec {p σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : σ ^ 2 = 1) :
    ‖psiVec p σ‖ = 1 := by
  rw [← qb.repr.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, psiVec_zero, psiVec_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hp0, hσ]
  simp

def psiState {p σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : σ ^ 2 = 1) : State qubit :=
  (⟨psiVec p σ, norm_psiVec hp0 hp1 hσ⟩ : PureState qubit).toState

theorem pop_psiState {p σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : σ ^ 2 = 1) :
    pop (psiState hp0 hp1 hσ) = p := by
  simp only [pop, psiState, PureState.toState_op, ent_rankOne, psiVec_one, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  nlinarith [Real.sq_sqrt hp0, hσ]

theorem coh_psiState {p σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : σ ^ 2 = 1) :
    coh (psiState hp0 hp1 hσ) = ((σ * (√(1 - p) * √p) : ℝ) : ℂ) := by
  simp only [coh, psiState, PureState.toState_op, ent_rankOne, psiVec_zero, psiVec_one,
    Complex.conj_ofReal]
  push_cast; ring

theorem normSq_coh_psiState {p σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : σ ^ 2 = 1) :
    Complex.normSq (coh (psiState hp0 hp1 hσ)) = p * (1 - p) := by
  rw [coh_psiState, Complex.normSq_ofReal]
  have h1 := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
  have h2 := Real.sq_sqrt hp0
  calc σ * (√(1 - p) * √p) * (σ * (√(1 - p) * √p)) = σ ^ 2 * (√(1 - p)) ^ 2 * (√p) ^ 2 := by ring
    _ = p * (1 - p) := by rw [hσ, h1, h2]; ring

def w2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem w2_nonneg : ∀ i, 0 ≤ w2 i := by intro i; fin_cases i <;> norm_num [w2]

theorem w2_sum : ∑ i, w2 i = 1 := by simp [w2]; norm_num

def psi2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Fin 2 → State qubit :=
  ![psiState hp0 hp1 (σ := 1) (by norm_num), psiState hp0 hp1 (σ := -1) (by norm_num)]

section lower
variable {γ ν : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
include hγ0 hγ1 hν0 hν1

theorem entropy_gadc_psiState {p σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : σ ^ 2 = 1) :
    (gadcState γ ν hγ0 hγ1 hν0 hν1 (psiState hp0 hp1 hσ)).vonNeumannEntropy =
      gdet (vfun γ ν p) := by
  rw [(entropy_eq_gdet _).1, qdet_gadc hγ0 hγ1 hν0 hν1, pop_psiState, normSq_coh_psiState, vfun_eq]

/-- The two-state ensemble `{½, ψ₊; ½, ψ₋}` attains the objective. -/
theorem holevoChi_gadc_psi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    State.holevoChi w2 w2_nonneg w2_sum
      (fun i => gadcState γ ν hγ0 hγ1 hν0 hν1 (psi2 hp0 hp1 i)) = objective γ ν p := by
  rw [State.holevoChi_def, objective_eq, (entropy_eq_gdet _).1]
  have hpop := pop_mix w2 w2_nonneg w2_sum
    (fun i => gadcState γ ν hγ0 hγ1 hν0 hν1 (psi2 hp0 hp1 i))
  have hcoh := coh_mix w2 w2_nonneg w2_sum
    (fun i => gadcState γ ν hγ0 hγ1 hν0 hν1 (psi2 hp0 hp1 i))
  simp only [Fin.sum_univ_two, w2, psi2, Matrix.cons_val_zero, Matrix.cons_val_one,
    pop_gadc hγ0 hγ1 hν0 hν1, coh_gadc hγ0 hγ1 hν0 hν1, pop_psiState, coh_psiState,
    entropy_gadc_psiState hγ0 hγ1 hν0 hν1] at hpop hcoh ⊢
  unfold qdet
  rw [hpop, hcoh]
  have h0 : ((1 / 2 : ℝ) : ℂ) * (↑√(1 - γ) * ↑(1 * (√(1 - p) * √p))) +
      ((1 / 2 : ℝ) : ℂ) * (↑√(1 - γ) * ↑(-1 * (√(1 - p) * √p))) = 0 := by push_cast; ring
  rw [h0, map_zero, sub_zero,
    show 1 / 2 * ((1 - γ) * p + γ * ν) + 1 / 2 * ((1 - γ) * p + γ * ν) = (1 - γ) * p + γ * ν
      by ring, gdet_mul_one_sub]
  ring

end lower

/-! ### One-shot Holevo information -/

theorem continuous_objective (γ ν : ℝ) : Continuous (objective γ ν) := by
  have : objective γ ν = fun p => Real.binEntropy ((1 - γ) * p + γ * ν) - gdet (vfun γ ν p) :=
    funext fun p => objective_eq p
  rw [this]
  exact (binEntropy_continuous.comp (by fun_prop)).sub
    (continuous_gdet.comp (by unfold vfun; fun_prop))

/-- **G1 (single-letter χ):** the one-shot Holevo information of the GADC equals the scalar
optimum `sup_{p ∈ [0,1]} [h₂((1-γ)p+γν) - g(v(p))]`. -/
theorem channelHolevo_gadc_eq_sSup_objective (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) = sSup (objective γ ν '' Set.Icc 0 1) := by
  have hbdd2 : BddAbove (objective γ ν '' Set.Icc 0 1) :=
    isCompact_Icc.bddAbove_image (continuous_objective γ ν).continuousOn
  have hne2 : (objective γ ν '' Set.Icc 0 1).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.2 zero_le_one)⟩
  have hub : ∀ x ∈ channelHolevoSet (gadcState γ ν hγ0 hγ1 hν0 hν1),
      x ≤ sSup (objective γ ν '' Set.Icc 0 1) := by
    rintro x ⟨k, w, hw, hs, ρ, rfl⟩
    exact (holevoChi_gadc_le hγ0 hγ1 hν0 hν1 w hw hs ρ).trans
      (le_csSup hbdd2 (Set.mem_image_of_mem _ (mean_pop_mem w hw hs ρ)))
  have hmem : ∀ p (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      objective γ ν p ∈ channelHolevoSet (gadcState γ ν hγ0 hγ1 hν0 hν1) :=
    fun p hp0 hp1 => ⟨2, w2, w2_nonneg, w2_sum, psi2 hp0 hp1,
      (holevoChi_gadc_psi hγ0 hγ1 hν0 hν1 hp0 hp1).symm⟩
  have hne1 : (channelHolevoSet (gadcState γ ν hγ0 hγ1 hν0 hν1)).Nonempty :=
    ⟨_, hmem 0 le_rfl zero_le_one⟩
  unfold channelHolevo
  refine le_antisymm (csSup_le hne1 hub) (csSup_le hne2 ?_)
  rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
  exact le_csSup ⟨_, hub⟩ (hmem p hp0 hp1)


end Native.GADC
