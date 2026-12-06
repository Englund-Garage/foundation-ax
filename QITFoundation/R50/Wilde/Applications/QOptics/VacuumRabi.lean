/- Port of the supplied upstream-Wilde Apache-2.0 source (qoptics C2, 2026-10-22); Jaynes–Cummings model
(resonant interaction picture `H = g(σ₊ ⊗ a + σ₋ ⊗ a†)`, vacuum Rabi oscillation
`|e,0⟩ ↦ cos(gt)|e,0⟩ − i sin(gt)|g,1⟩`), Wilde §21.6 / N&C §8.3.5 (amplitude damping with
`γ = sin²(gt)`). API names checked against the pinned Mathlib source under `.lake/packages/mathlib`. -/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.Wilde.Applications.QOptics.AmpDampDegradable
import QITFoundation.R50.Wilde.Applications.QOptics.AmpDampMatrix
import QITFoundation.R50.Wilde.Applications.QOptics.BeamSplitter
import QITFoundation.R50.Wilde.Applications.QOptics.PureLoss
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Ch21.AmplitudeDampingChannel
import QITFoundation.R50.Wilde.Ch21.Proposition21_6_2Achievable
import QITFoundation.R50.Wilde.Ch24.DegradableSingleLetter
import QITFoundation.R50.Wilde.Core.Coding.QuantumCapacity

/-!
# Jaynes–Cummings vacuum Rabi oscillation realises amplitude damping (qoptics C2, 2026-10-22)

Resonant interaction-picture JC Hamiltonian `H = g(σ₊ ⊗ a + σ₋ ⊗ a†)` with a cavity mode truncated at
`N+1` photons, propagator `U(t) = exp(−itH)` (a genuine matrix exponential). We derive the vacuum Rabi
oscillation `|e,0⟩ ↦ cos(gt)|e,0⟩ − i sin(gt)|g,1⟩`, prove that the atom-memory channel (cavity in
vacuum, evolve, discard the cavity) is `adMat (sin²(gt))` (phase convention `cos(gt) ≥ 0`), that the
joint state from `|e,0⟩` is pure, that its atom marginal has entropy `h₂(sin²(gt))` (one ebit = `log 2`
nats at `gt = π/4`), and the capacity converse, with degradability discharged by C1.

Ported from upstream-Wilde `Wilde.Applications.QOptics.VacuumRabi` (Apache-2.0).
-/

open AxQM Matrix

namespace Wilde.Applications.QOptics.JC
open Wilde.Applications.QOptics
noncomputable section

/-- Atom basis `0 = |g⟩`, `1 = |e⟩`; `σ₋ = |g⟩⟨e|`. -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
/-- `σ₊ = |e⟩⟨g|`. -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

/-- Atom ⊗ cavity index. -/
abbrev AC (N : ℕ) := Fin 2 × Fin (N + 2)

/-- Resonant interaction-picture **Jaynes–Cummings Hamiltonian** `H = g(σ₊ ⊗ a + σ₋ ⊗ a†)`. -/
def hJC (N : ℕ) (g : ℝ) : Matrix (AC N) (AC N) ℂ :=
  (g : ℂ) • (Matrix.kronecker sigmaPlus (ann (N + 1)) + Matrix.kronecker sigmaMinus (ann (N + 1))ᴴ)

/-- Propagator `U(t) = exp(−itH)`. -/
def uJC (N : ℕ) (g t : ℝ) : Matrix (AC N) (AC N) ℂ :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • hJC N g)

/-- Product ket `|a, n⟩`. -/
def jket {N : ℕ} (a : Fin 2) (n : Fin (N + 2)) : AC N → ℂ := Pi.single (a, n) 1

theorem jket_apply {N : ℕ} (a : Fin 2) (n : Fin (N + 2)) (p : AC N) :
    jket a n p = if p.1 = a ∧ p.2 = n then 1 else 0 := by
  simp [jket, Pi.single_apply, Prod.ext_iff]

theorem star_jket {N : ℕ} (a : Fin 2) (n : Fin (N + 2)) : star (jket (N := N) a n) = jket a n := by
  funext p; rw [Pi.star_apply, jket_apply]; split_ifs <;> simp

theorem kron_mulVec_single {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (i : m) (j : n) :
    Matrix.kronecker A B *ᵥ Pi.single (i, j) 1 = fun p => A p.1 i * B p.2 j := by
  funext p
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rfl

theorem sigmaPlus_apply (x y : Fin 2) : sigmaPlus x y = if x = 1 ∧ y = 0 then 1 else 0 := by
  simp [sigmaPlus, Matrix.single_apply, eq_comm]

theorem sigmaMinus_apply (x y : Fin 2) : sigmaMinus x y = if x = 0 ∧ y = 1 then 1 else 0 := by
  simp [sigmaMinus, Matrix.single_apply, eq_comm]

/-! ### Action of `H` on the ≤1-excitation sector -/

theorem hJC_ground_vacuum (N : ℕ) (g : ℝ) : hJC N g *ᵥ jket 0 0 = 0 := by
  rw [hJC, Matrix.smul_mulVec, Matrix.add_mulVec, jket, kron_mulVec_single, kron_mulVec_single]
  funext p
  simp only [ann_zero_right, sigmaMinus_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
    mul_zero, zero_add, smul_eq_mul]
  simp

theorem hJC_excited_vacuum (N : ℕ) (g : ℝ) : hJC N g *ᵥ jket 1 0 = (g : ℂ) • jket 0 1 := by
  rw [hJC, Matrix.smul_mulVec, Matrix.add_mulVec, jket, kron_mulVec_single, kron_mulVec_single]
  funext p
  simp only [ann_zero_right, sigmaMinus_apply, annH_zero_right, Pi.smul_apply, Pi.add_apply,
    mul_zero, zero_add, smul_eq_mul, jket_apply]
  split_ifs <;> simp_all

theorem hJC_ground_one (N : ℕ) (g : ℝ) : hJC N g *ᵥ jket 0 1 = (g : ℂ) • jket 1 0 := by
  rw [hJC, Matrix.smul_mulVec, Matrix.add_mulVec, jket, kron_mulVec_single, kron_mulVec_single]
  funext p
  simp only [ann_one_right, sigmaPlus_apply, sigmaMinus_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, jket_apply]
  split_ifs <;> simp_all

/-! ### Vacuum Rabi oscillation from the exponential -/

theorem uJC_ground_vacuum (N : ℕ) (g t : ℝ) : uJC N g t *ᵥ jket 0 0 = jket 0 0 := by
  have h : ((-(Complex.I * (t : ℂ))) • hJC N g) *ᵥ jket 0 0 = (0 : ℂ) • jket 0 0 := by
    rw [Matrix.smul_mulVec, hJC_ground_vacuum, smul_zero, zero_smul]
  rw [uJC, exp_mulVec_of_eigen _ _ _ h, NormedSpace.exp_zero, one_smul]

theorem hJC_eigen (N : ℕ) (g t : ℝ) (s : ℂ) (hs : s * s = 1) :
    ((-(Complex.I * (t : ℂ))) • hJC N g) *ᵥ (jket 1 0 + s • jket 0 1)
      = (s * (-(Complex.I * (t : ℂ))) * g) • (jket 1 0 + s • jket 0 1) := by
  rw [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hJC_excited_vacuum, hJC_ground_one]
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination (Complex.I * (t : ℂ)) * g * jket 0 1 p * hs

/-- **Vacuum Rabi oscillation**: `|e,0⟩ ↦ cos(gt)|e,0⟩ − i sin(gt)|g,1⟩`, for every truncation. -/
theorem uJC_vacuum_rabi (N : ℕ) (g t : ℝ) :
    uJC N g t *ᵥ jket 1 0
      = (Real.cos (g * t) : ℂ) • jket 1 0 - (Complex.I * (Real.sin (g * t) : ℂ)) • jket 0 1 := by
  have hp := exp_mulVec_of_eigen _ _ _ (hJC_eigen N g t 1 (by ring))
  have hm := exp_mulVec_of_eigen _ _ _ (hJC_eigen N g t (-1) (by ring))
  rw [show (1 : ℂ) * (-(Complex.I * (t : ℂ))) * g = -((g : ℂ) * t) * Complex.I by ring] at hp
  rw [show (-1 : ℂ) * (-(Complex.I * (t : ℂ))) * g = ((g : ℂ) * t) * Complex.I by ring] at hm
  have hsplit : jket (N := N) 1 0 = (1 / 2 : ℂ) • ((jket 1 0 + (1 : ℂ) • jket 0 1)
      + (jket 1 0 + (-1 : ℂ) • jket 0 1)) := by
    funext p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [uJC, hsplit, Matrix.mulVec_smul, Matrix.mulVec_add, hp, hm, ← Complex.exp_eq_exp_ℂ,
    Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.cos, Complex.sin]
  linear_combination (Complex.exp (-((g : ℂ) * t) * Complex.I)
    - Complex.exp ((g : ℂ) * t * Complex.I)) / 2 * jket 0 1 p * Complex.I_mul_I

/-! ### The atom-memory channel -/

/-- Trace over the cavity (second factor): `(Tr_C M) i j = ∑ₖ M (i,k) (j,k)`, the generic
`traceEnv` at the atom ⊗ cavity index. -/
def traceCavity {N : ℕ} (M : Matrix (AC N) (AC N) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  traceEnv M

/-- **Atom-memory channel**: cavity starts in vacuum, evolve for time `t`, discard the cavity. -/
def atomChannel (N : ℕ) (g t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  traceCavity (uJC N g t * Matrix.kronecker ρ (Matrix.single 0 0 1) * (uJC N g t)ᴴ)

theorem kron_vac_eq_sum {N : ℕ} (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.kronecker ρ (Matrix.single (0 : Fin (N + 2)) (0 : Fin (N + 2)) (1 : ℂ))
      = ∑ a : Fin 2, ∑ b : Fin 2, ρ a b • vecMulVec (jket (N := N) a 0) (jket (N := N) b 0) := by
  ext ⟨r1, r2⟩ ⟨s1, s2⟩
  have hL : Matrix.kronecker ρ (Matrix.single (0 : Fin (N + 2)) 0 (1 : ℂ)) (r1, r2) (s1, s2)
      = ρ r1 s1 * Matrix.single (0 : Fin (N + 2)) 0 (1 : ℂ) r2 s2 := rfl
  rw [hL]
  simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
  fin_cases r1 <;> fin_cases s1 <;> by_cases h2 : r2 = 0 <;> by_cases h3 : s2 = 0
  all_goals first
    | (simp [vecMulVec_apply, jket_apply, h2, h3]; done)
    | simp [vecMulVec_apply, jket_apply, h2, h3, Ne.symm h2]
    | simp [vecMulVec_apply, jket_apply, h2, h3, Ne.symm h3]

/-- **Bridge (cQED → QI): the JC atom-memory channel IS amplitude damping with `γ = sin²(gt)`**, for
every truncation (phase convention `cos(gt) ≥ 0`; otherwise it is AD followed by a `Z` conjugation). -/
theorem atomChannel_eq_adMat (N : ℕ) (g t : ℝ) (hc : 0 ≤ Real.cos (g * t))
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    atomChannel N g t ρ = adMat (Real.sin (g * t) ^ 2) ρ := by
  unfold atomChannel
  rw [kron_vac_eq_sum]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  simp only [conj_vecMulVec]
  simp only [star_jket]
  simp only [Fin.sum_univ_two, uJC_ground_vacuum, uJC_vacuum_rabi]
  have hcs : Real.sqrt (1 - Real.sin (g * t) ^ 2) = Real.cos (g * t) := by
    rw [← Real.cos_sq', Real.sqrt_sq hc]
  have hs2 : ((Real.sqrt (Real.sin (g * t) ^ 2) : ℝ) : ℂ) ^ 2 = Complex.sin ((g : ℂ) * t) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sq_nonneg _), Complex.ofReal_pow, Complex.ofReal_sin,
      Complex.ofReal_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceCavity, traceEnv, vecMulVec_apply, jket_apply, adMat, adK0, adK1, Matrix.mul_apply,
      Fin.sum_univ_two, hcs, Complex.conj_ofReal, Finset.sum_ite_eq',
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, star_jket, Matrix.vecMul, dotProduct,
      star_sub, star_smul]
  all_goals simp only [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.conj_ofReal]
  all_goals try (rw [Fintype.sum_eq_add 0 1 zero_ne_one (by rintro x ⟨h0, h1⟩; simp [h0, h1])])
  all_goals simp
  all_goals first
    | ring1
    | linear_combination (-(ρ 1 1 * Complex.sin ((g : ℂ) * t) ^ 2)) * Complex.I_mul_I - ρ 1 1 * hs2

/-! ### Atom–photon entanglement -/

/-- The joint state vector `U(t)|e,0⟩ = cos(gt)|e,0⟩ − i sin(gt)|g,1⟩`. -/
def rabiVec (N : ℕ) (g t : ℝ) : AC N → ℂ :=
  (Real.cos (g * t) : ℂ) • jket 1 0 - (Complex.I * (Real.sin (g * t) : ℂ)) • jket 0 1

/-- The joint atom–cavity state from `|e,0⟩` is the pure state `w w†`, with `w†w = 1`. -/
theorem joint_rabi_pure (N : ℕ) (g t : ℝ) :
    uJC N g t * vecMulVec (jket 1 0) (jket 1 0) * (uJC N g t)ᴴ
        = vecMulVec (rabiVec N g t) (star (rabiVec N g t)) ∧
      star (rabiVec N g t) ⬝ᵥ rabiVec N g t = 1 := by
  refine ⟨?_, ?_⟩
  · rw [conj_vecMulVec, star_jket, uJC_vacuum_rabi]; rfl
  · rw [dotProduct, Fintype.sum_eq_add ((1 : Fin 2), (0 : Fin (N + 2))) ((0 : Fin 2), (1 : Fin (N + 2)))
      (by simp) (by
        rintro ⟨a, n⟩ ⟨h1, h2⟩
        simp only [rabiVec, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, jket_apply, smul_eq_mul]
        have : ¬ (a = 1 ∧ n = 0) := fun h => h1 (Prod.ext h.1 h.2)
        have : ¬ (a = 0 ∧ n = 1) := fun h => h2 (Prod.ext h.1 h.2)
        simp [*])]
    simp only [rabiVec, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, jket_apply, smul_eq_mul]
    simp
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal]
    have := Real.sin_sq_add_cos_sq (g * t)
    have hc : ((Real.sin (g * t) : ℂ)) ^ 2 + ((Real.cos (g * t) : ℂ)) ^ 2 = 1 := by
      exact_mod_cast this
    simp only [Complex.ofReal_mul]
    linear_combination hc - ((Real.sin (g * t) : ℂ)) ^ 2 * Complex.I_mul_I

/-- The excited atom `|e⟩⟨e| = diag(0, 1)` (Wilde tier). -/
def excited : State qubit := Wilde.Ch21.adDiag 1 zero_le_one le_rfl

/-- **Atom marginal entropy after vacuum Rabi**: `S(AD_{sin²(gt)}(|e⟩⟨e|)) = h₂(sin²(gt))` (nats). -/
theorem entropy_ampDamp_excited (g t : ℝ) :
    (Wilde.Ch21.ampDampState (Real.sin (g * t) ^ 2) (sq_nonneg _) (Real.sin_sq_le_one _)
        excited).vonNeumannEntropy = Real.binEntropy (Real.sin (g * t) ^ 2) := by
  rw [excited, Wilde.Ch21.ampDampState_adDiag, Wilde.Ch21.adDiag_entropy, mul_one,
    Real.binEntropy_one_sub]

/-- **One ebit (`log 2` nats) at the quarter Rabi period** `gt = π/4`. -/
theorem entropy_ampDamp_excited_quarter (g t : ℝ) (h : g * t = Real.pi / 4) :
    (Wilde.Ch21.ampDampState (Real.sin (g * t) ^ 2) (sq_nonneg _) (Real.sin_sq_le_one _)
        excited).vonNeumannEntropy = Real.log 2 := by
  rw [entropy_ampDamp_excited, h, Real.sin_pi_div_four]
  have : (Real.sqrt 2 / 2) ^ 2 = 2⁻¹ := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [this, Real.binEntropy_two_inv]

/-! ### Capacity of the atom memory (degradability discharged by C1) -/

/-- **C2 headline.** -/
theorem quantumCapacity_atomMemory_le (N : ℕ) (g t : ℝ) (hc : 0 ≤ Real.cos (g * t))
    (hη : 1 / 2 ≤ Real.cos (g * t) ^ 2)
    {NAs : State (qubit ⊗ qubit) → State (qubit ⊗ qubit)}
    (hNAs : Wilde.Ch13.IsTensorChannel id
      (Wilde.Ch21.ampDampState (Real.sin (g * t) ^ 2) (sq_nonneg _) (Real.sin_sq_le_one _)) NAs) :
    (∀ ρ : State qubit,
        LinearMap.toMatrix Wilde.Ch21.qb.toBasis Wilde.Ch21.qb.toBasis
            ((Wilde.Ch21.ampDampState (Real.sin (g * t) ^ 2) (sq_nonneg _) (Real.sin_sq_le_one _) ρ).op
              : qubit.space →ₗ[ℂ] qubit.space)
          = atomChannel N g t (LinearMap.toMatrix Wilde.Ch21.qb.toBasis Wilde.Ch21.qb.toBasis
              (ρ.op : qubit.space →ₗ[ℂ] qubit.space))) ∧
      Wilde.Core.Coding.quantumCapacity
          (Wilde.Ch21.ampDampState (Real.sin (g * t) ^ 2) (sq_nonneg _) (Real.sin_sq_le_one _))
          (Wilde.Ch21.ampDampState_isChannel _ _ _)
        ≤ Wilde.Ch13.channelCoherentInfo NAs := by
  refine ⟨fun ρ => ?_, ?_⟩
  · rw [atomChannel_eq_adMat N g t hc]
    exact mat_ampDampState _ _ _ ρ
  · -- upstream-skew: ax-foundations exposes qubit nontriviality as a non-instance `abbrev`
    have : Nontrivial qubit.space := instNontrivialSpaceQubit
    exact Wilde.Ch24.quantumCapacity_le_channelCoherentInfo_of_isDegradable' _ _
      (isDegradable_ampDampState_of_le_half _ (sq_nonneg _)
        (sin_sq_le_half_of_half_le_cos_sq (g * t) hη)) hNAs

end
end Wilde.Applications.QOptics.JC
