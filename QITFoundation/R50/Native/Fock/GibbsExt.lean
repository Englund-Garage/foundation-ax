/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock EPnI ladder: the Gibbs / thermal-ensemble machinery: weighted families and
weighted square-root columns, gain and mode traces, the thermal generator (pairing, tracelessness),
eigen-ensembles and pairing transforms, the spectral gain with logarithmic summability, `GibbsData`
(probabilities, log-sandwich Parseval identity, spectral columns) and
`GibbsData.thermalGenerator_logarithmic_trace`.
Closely adapted from openai/math `OAI.InformationTheory.PhotonNumber.Gibbs` (Copyright OpenAI, Apache-2.0,
commit 1581d4cb); see NOTICE. -/
import QITFoundation.R50.Native.Fock.Ensemble
import QITFoundation.R50.Native.Fock.BeamOutput
import QITFoundation.R50.Native.Fock.Operators

namespace Native.Fock

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory
open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate

-- ===== adapted from OAI.InformationTheory.PhotonNumber.Gibbs lines 187-925 =====

namespace WeightedShift
open scoped BigOperators ComplexConjugate
variable {I K : Type*} [DecidableEq K]

theorem weighted_entries_summable (w : K → ℝ) (v : I → H K)
    (hv : Summable (fun i => ‖v i‖^2))
    (hm : Summable (fun k => w k^2 * (inner ℂ (lp.single 2 k 1)
      (TraceEnsemble.operator v (lp.single 2 k 1))).re)) :
    Summable (fun z : I × K => ‖((w z.2 : ℂ)*v z.1 z.2)‖^2) := by
  have hr (k : K) : HasSum (fun i => w k^2*‖v i k‖^2)
      (w k^2 * (inner ℂ (lp.single 2 k 1)
        (TraceEnsemble.operator v (lp.single 2 k 1))).re) := by
    have hh := (TraceEnsemble.hasSum_quadratic hv (lp.single 2 k 1)).mul_left (w k^2)
    simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using hh
  have hs : Summable (fun z : K × I => w z.1^2*‖v z.2 z.1‖^2) :=
    (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
      ⟨fun k => (hr k).summable, hm.congr (fun k => (hr k).tsum_eq.symm)⟩
  convert! hs.prod_symm using 1
  funext z
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

def weightedFamily (w : K → ℝ) (v : I → H K)
    (hs : Summable (fun z : I × K => ‖((w z.2 : ℂ)*v z.1 z.2)‖^2)) (i : I) : H K :=
  ⟨fun k => (w k : ℂ)*v i k,
    (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        ((summable_prod_of_nonneg (fun z : I × K => sq_nonneg
          ‖((w z.2 : ℂ)*v z.1 z.2)‖)).mp hs).1 i)⟩

omit [DecidableEq K] in
@[simp] theorem weightedFamily_apply (w : K → ℝ) (v : I → H K)
    (hs : Summable (fun z : I × K => ‖((w z.2 : ℂ)*v z.1 z.2)‖^2)) (i : I) (k : K) :
    weightedFamily w v hs i k=(w k:ℂ)*v i k := rfl

omit [DecidableEq K] in
theorem weightedFamily_summable (w : K → ℝ) (v : I → H K)
    (hs : Summable (fun z : I × K => ‖((w z.2 : ℂ)*v z.1 z.2)‖^2)) :
    Summable (fun i => ‖weightedFamily w v hs i‖^2) := by
  have ht := ((summable_prod_of_nonneg (fun z : I × K => sq_nonneg
    ‖((w z.2 : ℂ)*v z.1 z.2)‖)).mp hs).2
  apply ht.congr
  intro i
  exact (hasSum_square (weightedFamily w v hs i)).tsum_eq
end WeightedShift

namespace EntropyPhotonNumber
open QuantumTrace WeightedShift Annihilation
variable {n : ℕ}

theorem root_weighted_entries (m : ℕ) (ρ : FState n) (hm : FiniteMoment (2*m) ρ) :
    Summable (fun z : Occ n × Occ n =>
      ‖((numberWeight z.2^m : ℝ):ℂ)*rootColumn ρ z.1 z.2‖^2) := by
  apply weighted_entries_summable (fun k => numberWeight k^m) (rootColumn ρ)
    (rootColumn_norm ρ).summable
  simpa only [rootColumn_operator, ← pow_mul, mul_comm m 2, numberWeight,
    photons, Nat.cast_sum, mel, ket, FiniteMoment] using hm

def weightedRoot (m : ℕ) (ρ : FState n) (hm : FiniteMoment (2*m) ρ) :
    Occ n → FockSpace n :=
  weightedFamily (fun k => numberWeight k^m) (rootColumn ρ) (root_weighted_entries m ρ hm)

@[simp] theorem weightedRoot_apply (m : ℕ) (ρ : FState n) (hm : FiniteMoment (2*m) ρ)
    (i k : Occ n) : weightedRoot m ρ hm i k=((numberWeight k^m:ℝ):ℂ)*rootColumn ρ i k := rfl

theorem weightedRoot_summable (m : ℕ) (ρ : FState n) (hm : FiniteMoment (2*m) ρ) :
    Summable (fun i => ‖weightedRoot m ρ hm i‖^2) :=
  weightedFamily_summable _ _ _

theorem inverse_weightedRoot (m : ℕ) (ρ : FState n) (hm : FiniteMoment (2*m) ρ)
    (i : Occ n) : inverseWeight m (weightedRoot m ρ hm i)=rootColumn ρ i := by
  apply lp.ext
  funext k
  simp only [inverseWeight_apply, weightedRoot_apply, Complex.ofReal_pow]
  have hw : (numberWeight k:ℂ) ≠ 0 := by
    exact_mod_cast (show numberWeight k ≠ 0 by linarith [numberWeight_one_le k])
  field_simp
end EntropyPhotonNumber

namespace Annihilation
open EntropyPhotonNumber QuantumTrace
open scoped ComplexConjugate
variable {n : ℕ}

theorem inner_inverse_pair (a b : ℕ) (x y : FockSpace n) :
    inner ℂ (inverseWeight a x) (inverseWeight b y)=inner ℂ x (inverseWeight (a+b) y) := by
  rw [inverseWeight_add, ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inverseWeight_selfAdjoint a) x (inverseWeight b y)

theorem gain_trace (j : Fin n) (u : Bool) (x : FockSpace n) :
    inner ℂ (gain j u x) (inverseWeight 4 (gain j u x))=
      (‖unweightedGain j u (inverseWeight 2 x)‖^2:ℝ) := by
  have he : inverseWeight 2 (gain j u x)=unweightedGain j u (inverseWeight 2 x) :=
    congrArg (fun T : FockSpace n →L[ℂ] FockSpace n => T x) (gain_factor j u)
  rw [← inner_inverse_pair 2 2, he]
  rw [inner_self_eq_norm_sq_to_K]
  exact (map_pow Complex.ofRealHom _ 2).symm

theorem mode_trace_left (j : Fin n) (u : Bool) (x : FockSpace n) :
    inner ℂ (inverseWeight 1 x) (inverseWeight 4 (modeBound j u x))=
      (‖unweightedGain j u (inverseWeight 2 x)‖^2:ℝ) := by
  calc
    _ = inner ℂ (inverseWeight 3 x) (inverseWeight 2 (modeBound j u x)) := by
      rw [inner_inverse_pair, inner_inverse_pair]
    _ = _ := mode_quadratic j u x

theorem mode_trace_right (j : Fin n) (u : Bool) (x : FockSpace n) :
    inner ℂ (modeBound j u x) (inverseWeight 4 (inverseWeight 1 x))=
      (‖unweightedGain j u (inverseWeight 2 x)‖^2:ℝ) := by
  have hh := congrArg (starRingEnd ℂ) (mode_trace_left j u x)
  calc
    _ = inner ℂ (inverseWeight 4 (modeBound j u x)) (inverseWeight 1 x) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (inverseWeight_selfAdjoint 4) (modeBound j u x) (inverseWeight 1 x)).symm
    _ = _ := by simpa only [inner_conj_symm, Complex.conj_ofReal] using hh
end Annihilation

namespace WeightedGenerator
open EntropyPhotonNumber Annihilation
open scoped BigOperators
variable {n : ℕ} {I J : Type*}

theorem pairing_inverse_zero (r : ℝ) (x : I → FockSpace n) : pairing r x (inverseWeight 4)=0 := by
  unfold pairing CrossEnsemble.pairing
  simp only [gain_trace, mode_trace_left, mode_trace_right]
  apply Finset.sum_eq_zero
  intro j _hj
  ring

theorem trace_zero (b : HilbertBasis J ℂ (FockSpace n)) (r : ℝ) (x : I → FockSpace n)
    (hx : Summable (fun i => ‖x i‖^2)) :
    HasSum (fun k => inner ℂ (b k) (inverseWeight 4 (generator r x (b k)))) 0 := by
  simpa only [pairing_inverse_zero] using pairing_hasSum b r x hx (inverseWeight 4)
end WeightedGenerator

namespace CrossEnsemble
open scoped ComplexConjugate
variable {I J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem pairing_trace_sandwich (b : HilbertBasis J ℂ E) {u v : I → E}
    (hu : Summable (fun i => ‖u i‖^2)) (hv : Summable (fun i => ‖v i‖^2))
    (A Z : E →L[ℂ] E) :
    HasSum (fun k => inner ℂ (b k) (Z ((A ∘L operator u v ∘L A.adjoint) (b k))))
      (pairing u v (A.adjoint ∘L Z ∘L A)) := by
  rw [operator_sandwich hu hv A]
  have hh := pairing_trace b (applied_summable hu A) (applied_summable hv A) Z
  convert hh using 1
  unfold pairing
  apply tsum_congr
  intro i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
end CrossEnsemble

namespace WeightedGenerator
open EntropyPhotonNumber Annihilation
open scoped BigOperators
variable {n : ℕ} {I J : Type*}

theorem pairing_sandwich_hasSum (b : HilbertBasis J ℂ (FockSpace n)) (r : ℝ)
    (x : I → FockSpace n) (hx : Summable (fun i => ‖x i‖^2)) (A Z : FockSpace n →L[ℂ] FockSpace n) :
    HasSum (fun k => inner ℂ (b k) (Z ((A ∘L generator r x ∘L A.adjoint) (b k))))
      (pairing r x (A.adjoint ∘L Z ∘L A)) := by
  have ha (j : Fin n) (u : Bool) := CrossEnsemble.applied_summable hx (gain j u)
  have hb (j : Fin n) (u : Bool) := CrossEnsemble.applied_summable hx (modeBound j u)
  have hc := CrossEnsemble.applied_summable hx (inverseWeight 1)
  have h (j : Fin n) (u : Bool) :=
    (CrossEnsemble.pairing_trace_sandwich b (ha j u) (ha j u) A Z).sub
      (((CrossEnsemble.pairing_trace_sandwich b (hb j u) hc A Z).add
        (CrossEnsemble.pairing_trace_sandwich b hc (hb j u) A Z)).mul_left (2:ℂ)⁻¹)
  have hh := hasSum_sum fun j (_hj : j ∈ (Finset.univ : Finset (Fin n))) =>
    ((h j false).mul_left ((r+1:ℝ):ℂ)).add ((h j true).mul_left (r:ℂ))
  convert! hh using 1
  ext k
  simp only [generator, dissipator, ContinuousLinearMap.comp_apply, sum_apply, add_apply,
    sub_apply, smul_apply, map_sum, map_add, map_sub, map_smul,
    inner_sum, inner_sub_right, inner_add_right, inner_smul_right]
end WeightedGenerator

namespace EntropyPhotonNumber
open QuantumTrace Annihilation
variable {n : ℕ} {J : Type*}

def thermalGenerator (r : ℝ) (ρ : FState n) (hm : FiniteMoment 6 ρ) : FockSpace n →L[ℂ] FockSpace n :=
  inverseWeight 2 ∘L WeightedGenerator.generator r (weightedRoot 3 ρ hm) ∘L inverseWeight 2

theorem thermalGenerator_pairing (b : HilbertBasis J ℂ (FockSpace n))
    (r : ℝ) (ρ : FState n) (hm : FiniteMoment 6 ρ) (Z : FockSpace n →L[ℂ] FockSpace n) :
    HasSum (fun k => inner ℂ (b k) (Z (thermalGenerator r ρ hm (b k))))
      (WeightedGenerator.pairing r (weightedRoot 3 ρ hm) (inverseWeight 2 ∘L Z ∘L inverseWeight 2)) := by
  have hh := WeightedGenerator.pairing_sandwich_hasSum b r (weightedRoot 3 ρ hm)
    (weightedRoot_summable 3 ρ hm) (inverseWeight 2) Z
  have ha : (inverseWeight 2 : FockSpace n →L[ℂ] FockSpace n).adjoint=inverseWeight 2 :=
    inverseWeight_selfAdjoint 2
  simpa only [ha, thermalGenerator] using hh

theorem thermalGenerator_traceless (b : HilbertBasis J ℂ (FockSpace n))
    (r : ℝ) (ρ : FState n) (hm : FiniteMoment 6 ρ) :
    HasSum (fun k => inner ℂ (b k) (thermalGenerator r ρ hm (b k))) 0 := by
  have hh := thermalGenerator_pairing b r ρ hm (ContinuousLinearMap.id ℂ (FockSpace n))
  have hc : inverseWeight 2 ∘L ContinuousLinearMap.id ℂ (FockSpace n) ∘L inverseWeight 2 = inverseWeight 4 := by
    simp only [ContinuousLinearMap.id_comp]
    exact (inverseWeight_add 2 2).symm
  simpa only [ContinuousLinearMap.id_apply, hc, WeightedGenerator.pairing_inverse_zero] using hh
end EntropyPhotonNumber

namespace CrossEnsemble
open scoped ComplexConjugate
variable {I J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem sandwich_injective (X : E →L[ℂ] E) (hX : IsSelfAdjoint X)
    (hi : Function.Injective X) {A B : E →L[ℂ] E}
    (h : X ∘L A ∘L X = X ∘L B ∘L X) : A = B := by
  have hr : A ∘L X = B ∘L X := by
    ext y
    exact hi (congrArg (fun T : E →L[ℂ] E => T y) h)
  have hl := congrArg ContinuousLinearMap.adjoint hr
  simp only [ContinuousLinearMap.adjoint_comp, show X.adjoint=X from hX] at hl
  have ha : A.adjoint=B.adjoint := by
    ext y
    exact hi (congrArg (fun T : E →L[ℂ] E => T y) hl)
  simpa only [ContinuousLinearMap.adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint ha

theorem pairing_transform (x : I → E) (A B Z : E →L[ℂ] E) :
    pairing (fun i => A (x i)) (fun i => B (x i)) Z =
      pairing x x (B.adjoint ∘L Z ∘L A) := by
  unfold pairing
  apply tsum_congr
  intro i
  exact (ContinuousLinearMap.adjoint_inner_right B (x i) (Z (A (x i)))).symm

theorem pairing_transform_eq (b : HilbertBasis J ℂ E) {K : Type*}
    {x : I → E} {y : K → E} (hx : Summable (fun i => ‖x i‖^2))
    (hy : Summable (fun i => ‖y i‖^2)) (he : operator x x=operator y y)
    (A B Z : E →L[ℂ] E) :
    pairing (fun i => A (x i)) (fun i => B (x i)) Z =
      pairing (fun i => A (y i)) (fun i => B (y i)) Z := by
  rw [pairing_transform, pairing_transform]
  exact pairing_eq_of_operator_eq b hx hx hy hy he _

def eigenEnsemble (b : HilbertBasis J ℂ E) (p : J → ℝ) (j : J) : E :=
  (Real.sqrt (p j) : ℂ) • b j

omit [CompleteSpace E] in
theorem eigenEnsemble_norm (b : HilbertBasis J ℂ E) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (j : J) : ‖eigenEnsemble b p j‖^2=p j := by
  simp only [eigenEnsemble, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    b.orthonormal.norm_eq_one j, mul_one, sq_abs, Real.sq_sqrt (hp j)]

theorem eigenEnsemble_operator (b : HilbertBasis J ℂ E) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : Summable p) (T : E →L[ℂ] E) (hT : T.IsSymmetric)
    (he : ∀ j, T (b j)=(p j : ℂ) • b j) :
    operator (eigenEnsemble b p) (eigenEnsemble b p)=T := by
  have hn : Summable (fun j => ‖eigenEnsemble b p j‖^2) := by
    simpa only [eigenEnsemble_norm b p hp] using hs
  ext y
  apply ext_inner_left ℂ
  intro x
  have hprod (j : J) : inner ℂ x (eigenEnsemble b p j)*inner ℂ (eigenEnsemble b p j) y =
      inner ℂ x (b j)*inner ℂ (b j) (T y) := by
    have hsym := hT (b j) y
    change inner ℂ (T (b j)) y = inner ℂ (b j) (T y) at hsym
    rw [← hsym, he]
    simp only [eigenEnsemble, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    calc
      _ = ((Real.sqrt (p j) : ℂ)^2)*(inner ℂ x (b j)*inner ℂ (b j) y) := by ring
      _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt (hp j)]; ring
  exact (entry_hasSum hn hn x y).unique (by simpa only [hprod] using b.hasSum_inner_mul_inner x (T y))
end CrossEnsemble

namespace WeightedGenerator
open EntropyPhotonNumber Annihilation
variable {n : ℕ} {I J K : Type*}

theorem pairing_eq_of_operator_eq (b : HilbertBasis K ℂ (FockSpace n))
    {x : I → FockSpace n} {y : J → FockSpace n} (hx : Summable (fun i => ‖x i‖^2))
    (hy : Summable (fun i => ‖y i‖^2))
    (he : CrossEnsemble.operator x x=CrossEnsemble.operator y y)
    (r : ℝ) (Z : FockSpace n →L[ℂ] FockSpace n) : pairing r x Z=pairing r y Z := by
  unfold pairing
  congr 1
  funext j
  simp only [CrossEnsemble.pairing_transform_eq b hx hy he]
end WeightedGenerator

namespace EntropyPhotonNumber
open Annihilation CrossEnsemble
variable {n : ℕ} {J : Type*}

theorem weightedRoot_operator_eq (ρ : FState n) (hm : FiniteMoment 6 ρ)
    (b : HilbertBasis J ℂ (FockSpace n)) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hs : Summable p) (he : ∀ j, ρ.op (b j)=(p j : ℂ) • b j)
    (x : J → FockSpace n) (hx : Summable (fun j => ‖x j‖^2))
    (hi : ∀ j, inverseWeight 3 (x j)=eigenEnsemble b p j) :
    operator (weightedRoot 3 ρ hm) (weightedRoot 3 ρ hm)=operator x x := by
  apply sandwich_injective (inverseWeight 3) (inverseWeight_selfAdjoint 3) (inverseWeight_injective 3)
  have hleft := operator_sandwich (weightedRoot_summable 3 ρ hm) (weightedRoot_summable 3 ρ hm) (inverseWeight 3)
  have hright := operator_sandwich hx hx (inverseWeight 3)
  rw [show (inverseWeight 3 : FockSpace n →L[ℂ] FockSpace n).adjoint=inverseWeight 3 from inverseWeight_selfAdjoint 3] at hleft hright
  rw [hleft, hright]
  simp only [inverse_weightedRoot, hi]
  change TraceEnsemble.operator (rootColumn ρ)=operator (eigenEnsemble b p) (eigenEnsemble b p)
  rw [rootColumn_operator, eigenEnsemble_operator b p hp hs ρ.op ρ.positive.isSymmetric he]
end EntropyPhotonNumber

namespace Annihilation
open EntropyPhotonNumber QuantumTrace
open scoped ComplexConjugate
variable {n : ℕ}

theorem log_mode_left (S : FockSpace n →L[ℂ] FockSpace n) (hS : S.IsSymmetric)
    (x : FockSpace n) (c : ℝ)
    (he : S (inverseWeight 1 x) = (c : ℂ) • inverseWeight 5 x)
    (j : Fin n) (u : Bool) :
    inner ℂ (inverseWeight 1 x) (S (modeBound j u x)) =
      ((c*‖unweightedGain j u (inverseWeight 2 x)‖^2 : ℝ) : ℂ) := by
  have hsym := hS (inverseWeight 1 x) (modeBound j u x)
  change inner ℂ (S (inverseWeight 1 x)) (modeBound j u x) =
    inner ℂ (inverseWeight 1 x) (S (modeBound j u x)) at hsym
  rw [← hsym, he, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul]
  refine congrArg _ ?_
  calc
    _ = inner ℂ (inverseWeight 3 x) (inverseWeight 2 (modeBound j u x)) := by
      rw [show inverseWeight 5 x = inverseWeight 2 (inverseWeight 3 x) from
        congrArg (fun T : FockSpace n →L[ℂ] FockSpace n => T x) (inverseWeight_add 2 3)]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inverseWeight_selfAdjoint 2) _ _
    _ = _ := mode_quadratic j u x

theorem log_mode_right (S : FockSpace n →L[ℂ] FockSpace n) (hS : S.IsSymmetric)
    (x : FockSpace n) (c : ℝ)
    (he : S (inverseWeight 1 x) = (c : ℂ) • inverseWeight 5 x)
    (j : Fin n) (u : Bool) :
    inner ℂ (modeBound j u x) (S (inverseWeight 1 x)) =
      ((c*‖unweightedGain j u (inverseWeight 2 x)‖^2 : ℝ) : ℂ) := by
  have hs := hS (modeBound j u x) (inverseWeight 1 x)
  change inner ℂ (S (modeBound j u x)) (inverseWeight 1 x) =
    inner ℂ (modeBound j u x) (S (inverseWeight 1 x)) at hs
  rw [← hs, ← inner_conj_symm, log_mode_left S hS x c he j u, Complex.conj_ofReal]
end Annihilation

namespace WeightedGenerator
open EntropyPhotonNumber Annihilation
open scoped BigOperators ComplexConjugate
variable {n : ℕ} {J : Type*}

def spectralGain (b : HilbertBasis J ℂ (FockSpace n)) (x : J → FockSpace n)
    (j : Fin n) (u : Bool) (l r : J) : ℂ :=
  inner ℂ (b l) (unweightedGain j u (inverseWeight 2 (x r)))

theorem crossed_log_summable (b : HilbertBasis J ℂ (FockSpace n))
    (x : J → FockSpace n) (hx : Summable (fun r => ‖x r‖^2))
    (S : FockSpace n →L[ℂ] FockSpace n) (c : J → ℝ) (hc : ∀ l, 0 ≤ c l)
    (hf : ∀ y, HasSum (fun l => c l*‖inner ℂ (b l) (inverseWeight 2 y)‖^2)
      (inner ℂ y (S y)).re) (j : Fin n) (u : Bool) :
    Summable (fun a : J × J => c a.1*‖spectralGain b x j u a.1 a.2‖^2) := by
  have hcol (r : J) : HasSum (fun l => c l*‖spectralGain b x j u l r‖^2)
      (inner ℂ (gain j u (x r)) (S (gain j u (x r)))).re := by
    have he := congrArg (fun T : FockSpace n →L[ℂ] FockSpace n => T (x r)) (gain_factor j u)
    change inverseWeight 2 (gain j u (x r)) = unweightedGain j u (inverseWeight 2 (x r)) at he
    simpa only [he, spectralGain] using hf (gain j u (x r))
  have ha := CrossEnsemble.applied_summable hx (gain j u)
  have hs : Summable (fun r => (inner ℂ (gain j u (x r)) (S (gain j u (x r)))).re) :=
    ((CrossEnsemble.pairing_summable ha ha S).hasSum.mapL Complex.reCLM).summable
  suffices hs : Summable (fun a : J × J => c a.2*‖spectralGain b x j u a.2 a.1‖^2) from hs.prod_symm
  apply (summable_prod_of_nonneg (fun a : J × J => mul_nonneg (hc a.2) (sq_nonneg _))).mpr
  refine ⟨fun r => (hcol r).summable, ?_⟩
  simpa only [(hcol _).tsum_eq] using hs

theorem uncrossed_log_summable (b : HilbertBasis J ℂ (FockSpace n))
    (x : J → FockSpace n) (hx : Summable (fun r => ‖x r‖^2))
    (S : FockSpace n →L[ℂ] FockSpace n) (hS : S.IsSymmetric) (c : J → ℝ)
    (hc : ∀ l, 0 ≤ c l)
    (he : ∀ r, S (inverseWeight 1 (x r)) = (c r : ℂ) • inverseWeight 5 (x r))
    (j : Fin n) (u : Bool) :
    Summable (fun a : J × J => c a.2*‖spectralGain b x j u a.1 a.2‖^2) := by
  have hcol (r : J) : HasSum (fun l => c r*‖spectralGain b x j u l r‖^2)
      (c r*‖unweightedGain j u (inverseWeight 2 (x r))‖^2) := by
    exact (TraceEnsemble.basis_hasSum_norm_sq b _).mul_left _
  have ha := CrossEnsemble.applied_summable hx (modeBound j u)
  have hv := CrossEnsemble.applied_summable hx (inverseWeight 1)
  have hs := ((CrossEnsemble.pairing_summable ha hv S).hasSum.mapL Complex.reCLM).summable
  simp only [Complex.reCLM_apply, log_mode_left S hS _ _ (he _) j u, Complex.ofReal_re] at hs
  suffices hs : Summable (fun a : J × J => c a.1*‖spectralGain b x j u a.2 a.1‖^2) from hs.prod_symm
  apply (summable_prod_of_nonneg (fun a : J × J => mul_nonneg (hc a.1) (sq_nonneg _))).mpr
  refine ⟨fun r => (hcol r).summable, ?_⟩
  simpa only [(hcol _).tsum_eq] using hs

theorem tsum_prod_columns {I K : Type*} (f : I × K → ℝ) (hs : Summable f)
    (g : K → ℝ) (hc : ∀ k, HasSum (fun i => f (i,k)) (g k)) :
    (∑' a, f a) = ∑' k, g k := by
  rw [hs.tsum_prod, ← Summable.tsum_comm (f := fun i k => f (i,k)) hs]
  exact tsum_congr (fun k => (hc k).tsum_eq)

theorem dissipator_log_sum (b : HilbertBasis J ℂ (FockSpace n))
    (x : J → FockSpace n) (hx : Summable (fun r => ‖x r‖^2))
    (S : FockSpace n →L[ℂ] FockSpace n) (hS : S.IsSymmetric) (c : J → ℝ)
    (hc : ∀ l, 0 ≤ c l)
    (hf : ∀ y, HasSum (fun l => c l*‖inner ℂ (b l) (inverseWeight 2 y)‖^2)
      (inner ℂ y (S y)).re)
    (he : ∀ r, S (inverseWeight 1 (x r)) = (c r : ℂ) • inverseWeight 5 (x r))
    (j : Fin n) (u : Bool) :
    (CrossEnsemble.pairing (fun r => gain j u (x r)) (fun r => gain j u (x r)) S-
      (2:ℂ)⁻¹*(CrossEnsemble.pairing (fun r => modeBound j u (x r)) (fun r => inverseWeight 1 (x r)) S+
        CrossEnsemble.pairing (fun r => inverseWeight 1 (x r)) (fun r => modeBound j u (x r)) S)).re =
      ∑' a : J × J, (c a.1-c a.2)*‖spectralGain b x j u a.1 a.2‖^2 := by
  have hcross := crossed_log_summable b x hx S c hc hf j u
  have huncross := uncrossed_log_summable b x hx S hS c hc he j u
  have hg := CrossEnsemble.applied_summable hx (gain j u)
  have hm := CrossEnsemble.applied_summable hx (modeBound j u)
  have hv := CrossEnsemble.applied_summable hx (inverseWeight 1)
  have hgcol (r : J) : HasSum (fun l => c l*‖spectralGain b x j u l r‖^2)
      (inner ℂ (gain j u (x r)) (S (gain j u (x r)))).re := by
    have hi := congrArg (fun T : FockSpace n →L[ℂ] FockSpace n => T (x r)) (gain_factor j u)
    change inverseWeight 2 (gain j u (x r)) = unweightedGain j u (inverseWeight 2 (x r)) at hi
    simpa only [hi, spectralGain] using hf (gain j u (x r))
  have hmcol (r : J) : HasSum (fun l => c r*‖spectralGain b x j u l r‖^2)
      (c r*‖unweightedGain j u (inverseWeight 2 (x r))‖^2) :=
    (TraceEnsemble.basis_hasSum_norm_sq b _).mul_left _
  have hxval : (∑' a : J × J, c a.1*‖spectralGain b x j u a.1 a.2‖^2) =
      (CrossEnsemble.pairing (fun r => gain j u (x r)) (fun r => gain j u (x r)) S).re := by
    have ht := tsum_prod_columns (fun a : J × J => c a.1*‖spectralGain b x j u a.1 a.2‖^2)
      hcross (fun r => (inner ℂ (gain j u (x r)) (S (gain j u (x r)))).re) hgcol
    exact ht.trans (Complex.re_tsum (CrossEnsemble.pairing_summable hg hg S)).symm
  have hmval : (∑' a : J × J, c a.2*‖spectralGain b x j u a.1 a.2‖^2) =
      (CrossEnsemble.pairing (fun r => modeBound j u (x r)) (fun r => inverseWeight 1 (x r)) S).re := by
    rw [tsum_prod_columns (fun a : J × J => c a.2*‖spectralGain b x j u a.1 a.2‖^2)
      huncross (fun r => c r*‖unweightedGain j u (inverseWeight 2 (x r))‖^2) hmcol]
    change (∑' r, c r*‖unweightedGain j u (inverseWeight 2 (x r))‖^2) =
      (∑' r, inner ℂ (inverseWeight 1 (x r)) (S (modeBound j u (x r)))).re
    rw [Complex.re_tsum (CrossEnsemble.pairing_summable hm hv S)]
    apply tsum_congr
    intro r
    exact (congrArg Complex.re (log_mode_left S hS _ _ (he r) j u)).symm
  have hequal : CrossEnsemble.pairing (fun r => inverseWeight 1 (x r)) (fun r => modeBound j u (x r)) S =
      CrossEnsemble.pairing (fun r => modeBound j u (x r)) (fun r => inverseWeight 1 (x r)) S := by
    unfold CrossEnsemble.pairing
    apply tsum_congr
    intro r
    rw [log_mode_right S hS _ _ (he _) j u, log_mode_left S hS _ _ (he _) j u]
  calc
    _ = (CrossEnsemble.pairing (fun r => gain j u (x r)) (fun r => gain j u (x r)) S).re-
        (CrossEnsemble.pairing (fun r => modeBound j u (x r)) (fun r => inverseWeight 1 (x r)) S).re := by
      rw [hequal]
      rw [show (2:ℂ)⁻¹ * (CrossEnsemble.pairing (fun r => modeBound j u (x r)) (fun r => inverseWeight 1 (x r)) S + CrossEnsemble.pairing (fun r => modeBound j u (x r)) (fun r => inverseWeight 1 (x r)) S) = CrossEnsemble.pairing (fun r => modeBound j u (x r)) (fun r => inverseWeight 1 (x r)) S by ring]
      exact Complex.sub_re _ _
    _ = _ := by
      rw [← hxval, ← hmval, ← hcross.tsum_sub huncross]
      apply tsum_congr
      intro a
      ring
end WeightedGenerator

namespace EntropyPhotonNumber
open QuantumTrace Annihilation

structure GibbsData (n : ℕ) (k : ℝ) (ρ : FState n) where
  B : FockSpace n →L[ℂ] FockSpace n
  positive : B.IsPositive
  J : Type
  nonempty : Nonempty J
  basis : HilbertBasis J ℂ (FockSpace n)
  eigenval : J → ℝ
  positive_eigenval : ∀ j, 0 < eigenval j
  heat : Summable (fun j => Real.exp (-eigenval j))
  inverse_eigen : ∀ j, gibbsInverse rootNumberWeight rootNumberWeight_one_le k B (basis j) =
    (((eigenval j)⁻¹ : ℝ) : ℂ) • basis j
  operator_eq : ρ.op = spectralGibbs basis eigenval heat
  faithful : Function.Injective ρ.op
  moment : FiniteMoment 7 ρ

variable {n : ℕ} {k : ℝ} {ρ : FState n}

theorem inversePower_root_four :
    inversePower (rootNumberWeight (n := n)) rootNumberWeight_one_le 4 = inverseWeight 2 := by
  ext y i
  simp only [inversePower_apply, rootNumberWeight_pow_four, inverseWeight_apply,
    Complex.ofReal_inv, Complex.ofReal_pow]

theorem finiteMoment_mono {m l : ℕ} (hml : m ≤ l) (hρ : FiniteMoment l ρ) :
    FiniteMoment m ρ := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (ρ.positive.re_inner_nonneg_right _)) _ hρ
  intro i
  apply mul_le_mul_of_nonneg_right _ (ρ.positive.re_inner_nonneg_right _)
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (photons i)] : (1:ℝ) ≤ 1+↑(photons i)) hml

namespace GibbsData
variable (G : GibbsData n k ρ)

def logSandwich : FockSpace n →L[ℂ] FockSpace n :=
  logarithmSandwich (gibbsFactor (rootNumberWeight (n := n)) rootNumberWeight_one_le k G.B)
    (inverseWeight 2) (Real.log (heatPartition G.eigenval))

def probability (j : G.J) : ℝ := gibbsWeight G.eigenval j

def logCoefficient (j : G.J) : ℝ := -Real.log (G.probability j)

theorem probability_pos (j : G.J) : 0 < G.probability j := by
  let : Nonempty G.J := G.nonempty
  exact gibbsWeight_pos G.eigenval G.heat j

theorem probability_sum : HasSum G.probability 1 := by
  let : Nonempty G.J := G.nonempty
  exact gibbsWeight_hasSum G.eigenval G.heat

theorem logCoefficient_nonneg (j : G.J) : 0 ≤ G.logCoefficient j := by
  apply neg_nonneg.mpr
  apply Real.log_nonpos (G.probability_pos j).le
  have hh := G.probability_sum.summable.le_tsum j (fun i _ => (G.probability_pos i).le)
  rwa [G.probability_sum.tsum_eq] at hh

theorem eigen (j : G.J) : ρ.op (G.basis j)=(G.probability j : ℂ) • G.basis j := by
  let : Nonempty G.J := G.nonempty
  rw [G.operator_eq]
  exact spectralGibbs_eigen G.basis G.eigenval G.heat j

theorem logSandwich_symmetric (hk : 0 < k) : G.logSandwich.IsSymmetric := by
  have hA := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (gibbsFactor_strictPositive rootNumberWeight rootNumberWeight_one_le hk G.positive).nonneg
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  unfold logSandwich logarithmSandwich
  apply IsSelfAdjoint.add hA.isSelfAdjoint
  have hs : IsSelfAdjoint ((inverseWeight (n := n) 2)*(inverseWeight 2)) :=
    by simpa only [pow_two] using (inverseWeight_selfAdjoint (n := n) 2).pow 2
  exact (show IsSelfAdjoint (Real.log (heatPartition G.eigenval) : ℂ) from Complex.conj_ofReal _).smul hs

theorem logSandwich_parseval (hk : 0 < k) (y : FockSpace n) :
    HasSum (fun j => G.logCoefficient j*‖inner ℂ (G.basis j) (inverseWeight 2 y)‖^2)
      (inner ℂ y (G.logSandwich y)).re := by
  let : Nonempty G.J := G.nonempty
  have he (j : G.J) : ((inverseWeight (n := n) 2) *
      Ring.inverse (gibbsFactor (rootNumberWeight (n := n)) rootNumberWeight_one_le k G.B)*
      inverseWeight 2 : FockSpace n →L[ℂ] FockSpace n) (G.basis j)=(((G.eigenval j)⁻¹ : ℝ):ℂ) • G.basis j := by
    simpa only [gibbsInverse, inversePower_root_four] using G.inverse_eigen j
  exact gibbs_logarithmSandwich_parseval G.basis _ _
    (gibbsFactor_strictPositive _ _ hk G.positive)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (inverseWeight_selfAdjoint 2))
    (inverseWeight_injective 2) G.eigenval G.positive_eigenval he G.heat y

theorem logSandwich_preimage (hk : 0 < k) (j : G.J) (x : FockSpace n)
    (hi : inverseWeight 3 x = CrossEnsemble.eigenEnsemble G.basis G.probability j) :
    G.logSandwich (inverseWeight 1 x) =
      (G.logCoefficient j : ℂ) • inverseWeight 5 x := by
  let : Nonempty G.J := G.nonempty
  have he (j : G.J) : ((inverseWeight (n := n) 2) *
      Ring.inverse (gibbsFactor (rootNumberWeight (n := n)) rootNumberWeight_one_le k G.B)*
      inverseWeight 2 : FockSpace n →L[ℂ] FockSpace n) (G.basis j)=(((G.eigenval j)⁻¹ : ℝ):ℂ) • G.basis j := by
    simpa only [gibbsInverse, inversePower_root_four] using G.inverse_eigen j
  have hv : inverseWeight 2 (inverseWeight 1 x)=
      (Real.sqrt (G.probability j):ℂ) • G.basis j := by
    change (inverseWeight 2 ∘L inverseWeight 1) x = _
    rw [← inverseWeight_add]
    exact hi
  have hh := logarithmSandwich_eigen_preimage G.basis _ _
    (gibbsFactor_strictPositive _ _ hk G.positive) (inverseWeight_injective 2)
    G.eigenval G.positive_eigenval he (Real.log (heatPartition G.eigenval)) j
    (inverseWeight 1 x) (Real.sqrt (G.probability j):ℂ) hv
  have hc : G.eigenval j+Real.log (heatPartition G.eigenval)=G.logCoefficient j := by
    simp only [logCoefficient, probability, log_gibbsWeight G.eigenval G.heat]
  have hid : inverseWeight 2 ((Real.sqrt (G.probability j):ℂ) • G.basis j)=inverseWeight 5 x := by
    rw [← hv]
    change (inverseWeight 2 ∘L inverseWeight 2 ∘L inverseWeight 1) x= inverseWeight 5 x
    rw [← inverseWeight_add, ← inverseWeight_add]
  exact (hh.trans (by rw [hc, hid]))

theorem weighted_columns : ∃ x : G.J → FockSpace n,
    Summable (fun j => ‖x j‖^2) ∧
    (∀ j, inverseWeight 3 (x j)=CrossEnsemble.eigenEnsemble G.basis G.probability j) := by
  have hm6 := finiteMoment_mono (by norm_num : 6 ≤ 7) G.moment
  have hm : Summable (fun i => (numberWeight i^3)^2*
      (inner ℂ (sequenceBasis (Occ n) i) (ρ.op (sequenceBasis _ i))).re) := by
    have hb (i : Occ n) : sequenceBasis (Occ n) i = ket i := by
      ext a
      by_cases ha : i=a <;> simp [sequenceBasis_apply, ket, ha]
    simpa only [← pow_mul, show (3*2:ℕ)=6 from rfl, numberWeight, photons, Nat.cast_sum,
      FiniteMoment, mel, hb] using hm6
  obtain ⟨x, hx, hs, _⟩ := weighted_spectral_vectors G.basis ρ.op G.probability
    (fun j => (G.probability_pos j).le) G.eigen (fun i => numberWeight i^3) hm
  refine ⟨x, hs, fun j => ?_⟩
  apply lp.ext
  funext i
  simp only [inverseWeight_apply, hx, CrossEnsemble.eigenEnsemble, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow]
  have hw : (numberWeight i : ℂ) ≠ 0 := by
    exact_mod_cast (show numberWeight i ≠ 0 by linarith [numberWeight_one_le i])
  field_simp

end GibbsData
end EntropyPhotonNumber

namespace WeightedGenerator
open EntropyPhotonNumber Annihilation
variable {n : ℕ} {J : Type*}

def loweringEntry (b : HilbertBasis J ℂ (FockSpace n)) (p : J → ℝ)
    (x : J → FockSpace n) (j : Fin n) (l r : J) : ℂ :=
  spectralGain b x j false l r / (Real.sqrt (p r) : ℂ)

theorem spectralGain_adjoint (b : HilbertBasis J ℂ (FockSpace n))
    (p : J → ℝ) (x : J → FockSpace n)
    (hi : ∀ r, inverseWeight 3 (x r)=(Real.sqrt (p r):ℂ) • b r)
    (j : Fin n) (l r : J) :
    (Real.sqrt (p l):ℂ)*spectralGain b x j true l r =
      (Real.sqrt (p r):ℂ)*conj (spectralGain b x j false r l) := by
  have h := ladder_adjoint_pairing j (inverseWeight 2 (x l)) (inverseWeight 2 (x r))
  have hw (r : J) : inverseWeight 1 (inverseWeight 2 (x r))=(Real.sqrt (p r):ℂ) • b r := by
    change (inverseWeight 1 ∘L inverseWeight 2) (x r)=_
    rw [← inverseWeight_add]
    exact hi r
  rw [hw l, hw r, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  simpa only [spectralGain, unweightedGain, Bool.false_eq_true, ↓reduceIte,
    inner_conj_symm, mul_comm] using h.symm

theorem spectralGain_lowering (b : HilbertBasis J ℂ (FockSpace n))
    (p : J → ℝ) (hp : ∀ r, 0<p r) (x : J → FockSpace n) (j : Fin n) (l r : J) :
    spectralGain b x j false l r=(Real.sqrt (p r):ℂ)*loweringEntry b p x j l r := by
  unfold loweringEntry
  have h : (Real.sqrt (p r):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (hp r)).ne'
  field_simp

theorem spectralGain_raising (b : HilbertBasis J ℂ (FockSpace n))
    (p : J → ℝ) (hp : ∀ r, 0<p r) (x : J → FockSpace n)
    (hi : ∀ r, inverseWeight 3 (x r)=(Real.sqrt (p r):ℂ) • b r)
    (j : Fin n) (l r : J) :
    spectralGain b x j true r l=(Real.sqrt (p l):ℂ)*conj (loweringEntry b p x j l r) := by
  have he := spectralGain_adjoint b p x hi j r l
  rw [spectralGain_lowering b p hp x j l r, map_mul, Complex.conj_ofReal] at he
  have hn : (Real.sqrt (p r):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (hp r)).ne'
  apply mul_left_cancel₀ hn
  linear_combination he

theorem spectralGain_lowering_sq (b : HilbertBasis J ℂ (FockSpace n))
    (p : J → ℝ) (hp : ∀ r, 0<p r) (x : J → FockSpace n) (j : Fin n) (l r : J) :
    ‖spectralGain b x j false l r‖^2=p r*‖loweringEntry b p x j l r‖^2 := by
  rw [spectralGain_lowering b p hp, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp r).le]

theorem spectralGain_raising_sq (b : HilbertBasis J ℂ (FockSpace n))
    (p : J → ℝ) (hp : ∀ r, 0<p r) (x : J → FockSpace n)
    (hi : ∀ r, inverseWeight 3 (x r)=(Real.sqrt (p r):ℂ) • b r)
    (j : Fin n) (l r : J) :
    ‖spectralGain b x j true r l‖^2=p l*‖loweringEntry b p x j l r‖^2 := by
  rw [spectralGain_raising b p hp x hi, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp l).le,
    Complex.norm_conj]

theorem log_difference_summable (b : HilbertBasis J ℂ (FockSpace n))
    (x : J → FockSpace n) (hx : Summable (fun r => ‖x r‖^2))
    (S : FockSpace n →L[ℂ] FockSpace n) (hS : S.IsSymmetric) (c : J → ℝ)
    (hc : ∀ l, 0 ≤ c l)
    (hf : ∀ y, HasSum (fun l => c l*‖inner ℂ (b l) (inverseWeight 2 y)‖^2)
      (inner ℂ y (S y)).re)
    (he : ∀ r, S (inverseWeight 1 (x r)) = (c r : ℂ) • inverseWeight 5 (x r))
    (j : Fin n) (u : Bool) :
    Summable (fun a : J × J => (c a.1-c a.2)*‖spectralGain b x j u a.1 a.2‖^2) := by
  simpa only [sub_mul] using (crossed_log_summable b x hx S c hc hf j u).sub
    (uncrossed_log_summable b x hx S hS c hc he j u)

theorem thermal_log_spectral (b : HilbertBasis J ℂ (FockSpace n))
    (p : J → ℝ) (hp : ∀ r, 0<p r) (x : J → FockSpace n)
    (hx : Summable (fun r => ‖x r‖^2))
    (hi : ∀ r, inverseWeight 3 (x r)=(Real.sqrt (p r):ℂ) • b r)
    (S : FockSpace n →L[ℂ] FockSpace n) (hS : S.IsSymmetric) (c : J → ℝ)
    (hc : ∀ l, 0 ≤ c l)
    (hf : ∀ y, HasSum (fun l => c l*‖inner ℂ (b l) (inverseWeight 2 y)‖^2)
      (inner ℂ y (S y)).re)
    (he : ∀ r, S (inverseWeight 1 (x r)) = (c r : ℂ) • inverseWeight 5 (x r))
    (t : ℝ) :
    (pairing t x S).re = ∑ j, ∑' a : J × J,
      (c a.1-c a.2)*((t+1)*p a.2-t*p a.1)*‖loweringEntry b p x j a.1 a.2‖^2 := by
  unfold pairing
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [dissipator_log_sum b x hx S hS c hc hf he j false,
    dissipator_log_sum b x hx S hS c hc hf he j true]
  have hd := log_difference_summable b x hx S hS c hc hf he j false
  have hu := (log_difference_summable b x hx S hS c hc hf he j true).prod_symm
  simp only [Prod.swap] at hu
  rw [← (Equiv.prodComm J J).tsum_eq
      (fun a : J × J => (c a.1-c a.2)*‖spectralGain b x j true a.1 a.2‖^2)]
  change (t+1)*(∑' a : J × J, (c a.1-c a.2)*‖spectralGain b x j false a.1 a.2‖^2)+
    t*(∑' a : J × J, (c a.2-c a.1)*‖spectralGain b x j true a.2 a.1‖^2)=_
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hd.mul_left (t+1)).tsum_add (hu.mul_left t)]
  apply tsum_congr
  intro a
  rw [spectralGain_lowering_sq b p hp, spectralGain_raising_sq b p hp x hi]
  ring

end WeightedGenerator

namespace EntropyPhotonNumber
open QuantumTrace Annihilation
variable {n : ℕ} {k : ℝ} {ρ : FState n}
namespace GibbsData
variable (G : GibbsData n k ρ)

def spectralColumns : G.J → FockSpace n := Classical.choose G.weighted_columns

theorem spectralColumns_summable : Summable (fun r => ‖G.spectralColumns r‖^2) :=
  (Classical.choose_spec G.weighted_columns).1

theorem spectralColumns_inverse (r : G.J) :
    inverseWeight 3 (G.spectralColumns r)=CrossEnsemble.eigenEnsemble G.basis G.probability r :=
  (Classical.choose_spec G.weighted_columns).2 r

theorem spectralColumns_normalized :
    HasSum (fun r => ‖inverseWeight 3 (G.spectralColumns r)‖^2) 1 := by
  simpa only [G.spectralColumns_inverse,
    CrossEnsemble.eigenEnsemble_norm G.basis G.probability (fun r => (G.probability_pos r).le)]
    using G.probability_sum

theorem spectralColumns_operator (hm : FiniteMoment 6 ρ) :
    CrossEnsemble.operator (weightedRoot 3 ρ hm) (weightedRoot 3 ρ hm)=
      CrossEnsemble.operator G.spectralColumns G.spectralColumns := by
  exact weightedRoot_operator_eq ρ hm G.basis G.probability
    (fun r => (G.probability_pos r).le) G.probability_sum.summable G.eigen
    G.spectralColumns G.spectralColumns_summable G.spectralColumns_inverse

theorem thermalGenerator_logarithmic_trace (hk : 0<k) (hm : FiniteMoment 6 ρ) (t : ℝ) :
    (WeightedGenerator.pairing t (weightedRoot 3 ρ hm) G.logSandwich).re =
      ∑ j, ∑' a : G.J × G.J,
        (G.logCoefficient a.1-G.logCoefficient a.2)*
        ((t+1)*G.probability a.2-t*G.probability a.1)*
        ‖WeightedGenerator.loweringEntry G.basis G.probability G.spectralColumns j a.1 a.2‖^2 := by
  rw [WeightedGenerator.pairing_eq_of_operator_eq G.basis
    (weightedRoot_summable 3 ρ hm) G.spectralColumns_summable (G.spectralColumns_operator hm)]
  exact WeightedGenerator.thermal_log_spectral G.basis G.probability G.probability_pos
    G.spectralColumns G.spectralColumns_summable G.spectralColumns_inverse
    G.logSandwich (G.logSandwich_symmetric hk) G.logCoefficient G.logCoefficient_nonneg
    (G.logSandwich_parseval hk) (fun r => G.logSandwich_preimage hk r _ (G.spectralColumns_inverse r)) t

end GibbsData
end EntropyPhotonNumber

end

end Native.Fock
