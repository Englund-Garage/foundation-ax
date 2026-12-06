/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native coding layer: superadditivity of the channel Holevo
information along the block channels, `n χ(E) ≤ χ(E^{⊗n})`, from product input ensembles. Holevo χ
is additive on product ensembles (entropy additivity on `tmul`, `State.vonNeumannEntropy_tmul`) and
invariant under transport (`State.vonNeumannEntropy_congr`) and reindexing; the `(m+n)`-use channel
acts on transported products as the product of the `m`- and `n`-use channels
(`blockChannel_tensorPowAdd_congr`). Literature: Wilde, QIT 2nd ed., §13.3 / §20.4 (the easy
direction of additivity). -/
import QITFoundation.R50.Native.Coding.ClassicalCapacity
import QITFoundation.R50.Wilde.Core.Coding.TensorPowerSplit
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.API.MaximallyMixed
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.R50.Wilde.Core.Coding.KrausPowOperator

/-!
# Superadditivity of the channel Holevo information along block channels

* `State.mix_tmul_prod`, `State.holevoChi_tmul_prod`: mixtures / χ of product ensembles.
* `State.holevoChi_congr`, `State.holevoChi_reindex`: transport and reindexing invariance.
* `channelHolevoSet_bddAbove`: `χ ≤ log dim` on every channel's Holevo set.
* `channelHolevo_blockChannel_one`: `χ(E^{⊗1}) = χ(E)`.
* `channelHolevo_block_add_le`: `χ(E^{⊗m}) + χ(E^{⊗n}) ≤ χ(E^{⊗(m+n)})`.
* `nsmul_channelHolevo_le_block`: `n χ(E) ≤ χ(E^{⊗n})` for `n ≥ 1`.
-/

open AxQM Wilde.Core Wilde.Core.Coding

noncomputable section
namespace Native

section Ensembles
variable {A B : QSystem}

theorem mapL_smul_left (c : ℂ) (f : A.space →L[ℂ] A.space) (g : B.space →L[ℂ] B.space) :
    TensorProduct.mapL (c • f) g = c • TensorProduct.mapL f g := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext'
  intro x y
  simp [TensorProduct.smul_tmul']

theorem mapL_smul_right (c : ℂ) (f : A.space →L[ℂ] A.space) (g : B.space →L[ℂ] B.space) :
    TensorProduct.mapL f (c • g) = c • TensorProduct.mapL f g := by
  apply ContinuousLinearMap.coe_injective
  apply TensorProduct.ext'
  intro x y
  simp [TensorProduct.tmul_smul]

theorem State.mix_tmul_prod {k l : Type*} [Fintype k] [Fintype l]
    (p : k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (q : l → ℝ) (hq : ∀ j, 0 ≤ q j) (ht : ∑ j, q j = 1)
    (ρ : k → State A) (σ : l → State B)
    (hpq : ∀ x : k × l, 0 ≤ p x.1 * q x.2) (hst : ∑ x : k × l, p x.1 * q x.2 = 1) :
    State.mix (fun x : k × l => p x.1 * q x.2) hpq hst (fun x => (ρ x.1).tmul (σ x.2)) =
      (State.mix p hp hs ρ).tmul (State.mix q hq ht σ) := by
  apply State.ext
  simp only [State.mix_op, State.tmul_op, Fintype.sum_prod_type, Complex.ofReal_mul]
  rw [TensorProduct.mapL_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.mapL_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mapL_smul_left, mapL_smul_right, smul_smul]
  rfl

theorem State.mix_congr {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ρ : ι → State A) (e : A ≃ₛ B) :
    State.mix p hp hs (fun i => (ρ i).congr e) = (State.mix p hp hs ρ).congr e := by
  apply State.ext
  simp only [State.mix_op, State.congr_op, map_sum, map_smul]

theorem State.holevoChi_congr {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ρ : ι → State A) (e : A ≃ₛ B) :
    State.holevoChi p hp hs (fun i => (ρ i).congr e) = State.holevoChi p hp hs ρ := by
  simp only [State.holevoChi_def, State.mix_congr, State.vonNeumannEntropy_congr]

theorem State.holevoChi_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ρ : ι → State A)
    (hp' : ∀ i, 0 ≤ p (e i)) (hs' : ∑ i, p (e i) = 1) :
    State.holevoChi (fun i => p (e i)) hp' hs' (fun i => ρ (e i)) = State.holevoChi p hp hs ρ := by
  have hm : State.mix (fun i => p (e i)) hp' hs' (fun i => ρ (e i)) = State.mix p hp hs ρ := by
    apply State.ext
    simp only [State.mix_op]
    exact e.sum_comp (fun i => (p i : ℂ) • (ρ i).op)
  rw [State.holevoChi_def, State.holevoChi_def, hm,
    e.sum_comp (fun i => p i * (ρ i).vonNeumannEntropy)]

theorem State.holevoChi_tmul_prod {k l : Type*} [Fintype k] [Fintype l]
    (p : k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (q : l → ℝ) (hq : ∀ j, 0 ≤ q j) (ht : ∑ j, q j = 1)
    (ρ : k → State A) (σ : l → State B)
    (hpq : ∀ x : k × l, 0 ≤ p x.1 * q x.2) (hst : ∑ x : k × l, p x.1 * q x.2 = 1) :
    State.holevoChi (fun x : k × l => p x.1 * q x.2) hpq hst (fun x => (ρ x.1).tmul (σ x.2)) =
      State.holevoChi p hp hs ρ + State.holevoChi q hq ht σ := by
  rw [State.holevoChi_def, State.holevoChi_def, State.holevoChi_def,
    State.mix_tmul_prod p hp hs q hq ht ρ σ, State.vonNeumannEntropy_tmul]
  simp only [State.vonNeumannEntropy_tmul, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, p i * q j * (ρ i).vonNeumannEntropy = ∑ i, p i * (ρ i).vonNeumannEntropy := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ht, mul_one]
  have h2 : ∑ i, ∑ j, p i * q j * (σ j).vonNeumannEntropy = ∑ j, q j * (σ j).vonNeumannEntropy := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs, one_mul]
  rw [h1, h2]; ring

end Ensembles

section Block
variable {S : QSystem} {E : State S → State S}

theorem blockChannel_add_tmul_congr (hE : IsChannel E) (m n : ℕ)
    (ρ : State (S ^⊗ₛ m)) (σ : State (S ^⊗ₛ n)) :
    blockChannel E hE (m + n) ((ρ.tmul σ).congr (QSystem.tensorPowAdd S m n).symm) =
      ((blockChannel E hE m ρ).tmul (blockChannel E hE n σ)).congr
        (QSystem.tensorPowAdd S m n).symm := by
  rw [← blockChannel_tensorPowAdd_congr hE m n ρ σ, State.congr_symm_congr]

/-- Product ensembles: `χ`-values of the `m`- and `n`-use channels add into the `(m+n)`-use set. -/
theorem add_mem_channelHolevoSet_block (hE : IsChannel E) (m n : ℕ) {x y : ℝ}
    (hx : x ∈ channelHolevoSet (blockChannel E hE m))
    (hy : y ∈ channelHolevoSet (blockChannel E hE n)) :
    x + y ∈ channelHolevoSet (blockChannel E hE (m + n)) := by
  obtain ⟨k, p, hp, hs, ρ, rfl⟩ := hx
  obtain ⟨l, q, hq, ht, σ, rfl⟩ := hy
  set e := QSystem.tensorPowAdd S m n
  set f : Fin (k * l) ≃ Fin k × Fin l := finProdFinEquiv.symm
  have hpq : ∀ x : Fin k × Fin l, 0 ≤ p x.1 * q x.2 := fun x => mul_nonneg (hp _) (hq _)
  have hst : ∑ x : Fin k × Fin l, p x.1 * q x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ht, mul_one, hs]
  have hw : ∀ t, 0 ≤ p (f t).1 * q (f t).2 := fun t => hpq (f t)
  have hws : ∑ t, p (f t).1 * q (f t).2 = 1 := by
    rw [f.sum_comp (fun x => p x.1 * q x.2)]; exact hst
  refine ⟨k * l, fun t => p (f t).1 * q (f t).2, hw, hws,
    fun t => ((ρ (f t).1).tmul (σ (f t).2)).congr e.symm, ?_⟩
  have hout : (fun t => blockChannel E hE (m + n) (((ρ (f t).1).tmul (σ (f t).2)).congr e.symm)) =
      fun t => ((blockChannel E hE m (ρ (f t).1)).tmul (blockChannel E hE n (σ (f t).2))).congr
        e.symm := funext fun t => blockChannel_add_tmul_congr hE m n _ _
  rw [hout, State.holevoChi_reindex f (fun x : Fin k × Fin l => p x.1 * q x.2) hpq hst
    (fun x => ((blockChannel E hE m (ρ x.1)).tmul (blockChannel E hE n (σ x.2))).congr e.symm),
    State.holevoChi_congr _ _ _ (fun x : Fin k × Fin l =>
      (blockChannel E hE m (ρ x.1)).tmul (blockChannel E hE n (σ x.2)))]
  exact (State.holevoChi_tmul_prod p hp hs q hq ht (fun i => blockChannel E hE m (ρ i))
    (fun j => blockChannel E hE n (σ j)) hpq hst).symm

end Block

section Sup
variable {T : QSystem}

theorem channelHolevoSet_bddAbove (F : State T → State T) :
    BddAbove (channelHolevoSet F) := by
  refine ⟨Real.log (Module.finrank ℂ T.space : ℝ), ?_⟩
  rintro x ⟨k, p, hp, hs, ρ, rfl⟩
  rw [State.holevoChi_def]
  have h1 := State.vonNeumannEntropy_le_log_finrank (State.mix p hp hs fun i => F (ρ i))
  have h2 : 0 ≤ ∑ i, p i * (F (ρ i)).vonNeumannEntropy :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (State.vonNeumannEntropy_nonneg _)
  linarith

theorem channelHolevoSet_nonempty (F : State T → State T) (τ : State T) :
    (channelHolevoSet F).Nonempty :=
  ⟨_, 1, fun _ => 1, fun _ => zero_le_one, by simp, fun _ => τ, rfl⟩

end Sup

section Block1
variable {S : QSystem} {E : State S → State S}

theorem channelHolevoSet_blockChannel_one (hE : IsChannel E) :
    channelHolevoSet (blockChannel E hE 1) = channelHolevoSet E := by
  set e := QSystem.tensorPowOne S
  ext x
  constructor
  · rintro ⟨k, p, hp, hs, τ, rfl⟩
    refine ⟨k, p, hp, hs, fun i => (τ i).congr e.symm, ?_⟩
    have hout : (fun i => blockChannel E hE 1 (τ i)) = fun i => (E ((τ i).congr e.symm)).congr e := by
      funext i
      rw [← blockChannel_tensorPowOne_congr hE, State.congr_congr_symm]
    rw [hout, State.holevoChi_congr]
  · rintro ⟨k, p, hp, hs, ρ, rfl⟩
    refine ⟨k, p, hp, hs, fun i => (ρ i).congr e, ?_⟩
    have hout : (fun i => blockChannel E hE 1 ((ρ i).congr e)) = fun i => (E (ρ i)).congr e :=
      funext fun i => blockChannel_tensorPowOne_congr hE (ρ i)
    rw [hout, State.holevoChi_congr]

theorem channelHolevo_blockChannel_one (hE : IsChannel E) :
    channelHolevo (blockChannel E hE 1) = channelHolevo E := by
  unfold channelHolevo; rw [channelHolevoSet_blockChannel_one]

theorem channelHolevo_block_add_le [Nontrivial S.space] (hE : IsChannel E)
    (m n : ℕ) :
    channelHolevo (blockChannel E hE m) + channelHolevo (blockChannel E hE n) ≤
      channelHolevo (blockChannel E hE (m + n)) := by
  have : ∀ k : ℕ, Nontrivial ((S ^⊗ₛ k).space) := fun k => nontrivial_tensorPow_space k
  unfold channelHolevo
  have hC := channelHolevoSet_bddAbove (blockChannel E hE (m + n))
  have hA := channelHolevoSet_nonempty (blockChannel E hE m) (maximallyMixedState _)
  have hB := channelHolevoSet_nonempty (blockChannel E hE n) (maximallyMixedState _)
  have key : ∀ y ∈ channelHolevoSet (blockChannel E hE n),
      sSup (channelHolevoSet (blockChannel E hE m)) + y ≤
        sSup (channelHolevoSet (blockChannel E hE (m + n))) := by
    intro y hy
    have : sSup (channelHolevoSet (blockChannel E hE m)) ≤
        sSup (channelHolevoSet (blockChannel E hE (m + n))) - y :=
      csSup_le hA fun x hx => by
        have := le_csSup hC (add_mem_channelHolevoSet_block hE m n hx hy)
        linarith
    linarith
  have : sSup (channelHolevoSet (blockChannel E hE n)) ≤
      sSup (channelHolevoSet (blockChannel E hE (m + n))) -
        sSup (channelHolevoSet (blockChannel E hE m)) :=
    csSup_le hB fun y hy => by have := key y hy; linarith
  linarith

/-- **Superadditivity of the channel Holevo information along block channels**:
`n χ(E) ≤ χ(E^{⊗n})` for `n ≥ 1` (product-ensemble inputs). -/
theorem nsmul_channelHolevo_le_block [Nontrivial S.space] (hE : IsChannel E)
    (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * channelHolevo E ≤ channelHolevo (blockChannel E hE n) := by
  induction n, hn using Nat.le_induction with
  | base => rw [channelHolevo_blockChannel_one, Nat.cast_one, one_mul]
  | succ n hn ih =>
    have h := channelHolevo_block_add_le hE n 1
    rw [channelHolevo_blockChannel_one] at h
    push_cast
    linarith

end Block1

end Native
