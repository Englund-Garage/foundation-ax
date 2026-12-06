/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer, milestone G2a: the Kraus form of the n-use GADC. A Kraus family is
determined up to its Kraus sum, so `blockChannel` (built from a `Classical.choose` Kraus family) is the
state map of the n-fold power of the explicit four-element KSW family. Generic part: equal Kraus
sums give equal Kraus sums of all tensor powers (induction through `tensorPowAdd n 1` and
product-state extensionality). -/
import QITFoundation.R50.Native.GADC.Basic
import QITFoundation.R50.Native.Coding.HolevoBlock
import QITFoundation.R50.Native.Coding.Converse
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.Wilde.Core.Coding.TensorPowerSplit
import QITFoundation.R50.Wilde.Core.TensorChannelExt

/-!
# Kraus form of the n-use GADC

* `krausSumₗ_krausPow_congr`: `krausSumₗ A = krausSumₗ B → krausSumₗ (krausPow A n) = krausSumₗ (krausPow B n)`.
* `krausSumₗ_eq_of_forall_state`: agreement on states determines the Kraus sum.
* `blockChannel_gadc_eq_krausState`: `𝒜^{⊗n} = krausState (krausPow (kraus γ ν) n) _`.
* `nsmul_channelHolevo_gadc_le_block`: `n χ(𝒜) ≤ χ(𝒜^{⊗n})` (the `≥` half of `channelHolevo_gadc_block`).
-/

open AxQM Wilde.Core Wilde.Core.Coding ContinuousLinearMap

noncomputable section
namespace Native.GADC

variable {S : QSystem} {κ κ' : Type*} [Fintype κ] [Fintype κ']

theorem krausSumₗ_krausPow_zero_congr (A : κ → S.space →L[ℂ] S.space)
    (B : κ' → S.space →L[ℂ] S.space) :
    krausSumₗ (krausPow A 0) = krausSumₗ (krausPow B 0) := by
  classical
  have hK : ∀ (k : Fin 0 → κ) (k' : Fin 0 → κ'), krausPow A 0 k = krausPow B 0 k' := by
    intro k k'
    unfold krausPow
    congr 1
    funext i; exact i.elim0
  ext X : 1
  rw [krausSumₗ_apply, krausSumₗ_apply, Fintype.sum_unique, Fintype.sum_unique,
    hK default default]

theorem krausSumₗ_krausPow_one_congr (A : κ → S.space →L[ℂ] S.space)
    (B : κ' → S.space →L[ℂ] S.space) (h : krausSumₗ A = krausSumₗ B) :
    krausSumₗ (krausPow A 1) = krausSumₗ (krausPow B 1) := by
  ext Y : 1
  have e := (QSystem.tensorPowOne S).toIsometry.conjStarAlgEquiv.apply_symm_apply Y
  rw [← e, ← conj_krausSum_one, ← conj_krausSum_one, h]

theorem krausSumₗ_krausPow_add_congr (A : κ → S.space →L[ℂ] S.space)
    (B : κ' → S.space →L[ℂ] S.space) (m n : ℕ)
    (hm : krausSumₗ (krausPow A m) = krausSumₗ (krausPow B m))
    (hn : krausSumₗ (krausPow A n) = krausSumₗ (krausPow B n)) :
    krausSumₗ (krausPow A (m + n)) = krausSumₗ (krausPow B (m + n)) := by
  have hprod := superoperator_ext_of_forall_tmul (S := S ^⊗ₛ m) (T := S ^⊗ₛ n)
    (Φ := krausSumₗ (fun p : (Fin m → κ) × (Fin n → κ) =>
        TensorProduct.mapL (krausPow A m p.1) (krausPow A n p.2)))
    (Ψ := krausSumₗ (fun p : (Fin m → κ') × (Fin n → κ') =>
        TensorProduct.mapL (krausPow B m p.1) (krausPow B n p.2))) fun ρ σ => by
      refine (krausSumₗ_mapL_prod (krausPow A m) (krausPow A n) ρ.op σ.op).trans ?_
      refine Eq.trans ?_ (krausSumₗ_mapL_prod (krausPow B m) (krausPow B n) ρ.op σ.op).symm
      rw [hm, hn]
  ext X : 1
  refine (QSystem.tensorPowAdd S m n).toIsometry.conjStarAlgEquiv.injective ?_
  refine (conj_krausSum_krausPow A m n X).trans (Eq.trans ?_ (conj_krausSum_krausPow B m n X).symm)
  exact LinearMap.congr_fun hprod _

theorem krausSumₗ_krausPow_congr (A : κ → S.space →L[ℂ] S.space)
    (B : κ' → S.space →L[ℂ] S.space) (h : krausSumₗ A = krausSumₗ B)
    (n : ℕ) : krausSumₗ (krausPow A n) = krausSumₗ (krausPow B n) := by
  induction n with
  | zero => exact krausSumₗ_krausPow_zero_congr A B
  | succ n ih =>
    exact krausSumₗ_krausPow_add_congr A B n 1 ih (krausSumₗ_krausPow_one_congr A B h)

/-- Two Kraus families with the same action on states have the same Kraus sum. -/
theorem krausSumₗ_eq_of_forall_state (A : κ → S.space →L[ℂ] S.space)
    (B : κ' → S.space →L[ℂ] S.space) (h : ∀ ρ : State S, krausSumₗ A ρ.op = krausSumₗ B ρ.op) :
    krausSumₗ A = krausSumₗ B :=
  LinearMap.ext_on_range (span_range_state_op (S := S)) h

/-- **Kraus form of the n-use GADC**: `𝒜^{⊗n}` is the state map of the n-fold power of the
explicit four-element GADC Kraus family. -/
theorem blockChannel_gadc_eq_krausState (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (n : ℕ) :
    blockChannel (gadcState γ ν hγ0 hγ1 hν0 hν1) (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) n =
      krausState (krausPow (kraus γ ν) n)
        (krausPow_complete _ (kraus_completeness γ ν hγ0 hγ1 hν0 hν1) n) := by
  have hE := gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1
  have hspec := (Classical.choose_spec (exists_kraus_of_isChannel hE)).2
  have h1 : krausSumₗ (Classical.choose (exists_kraus_of_isChannel hE)) = krausSumₗ (kraus γ ν) :=
    krausSumₗ_eq_of_forall_state _ _ fun ρ => by
      rw [← hspec ρ, gadcState_op_eq_kraus]
  funext ρ
  apply State.ext
  show krausSumₗ _ ρ.op = krausSumₗ _ ρ.op
  rw [krausSumₗ_krausPow_congr _ _ h1 n]

/-- **G2b**: the easy half of block additivity for the GADC, `n χ(𝒜) ≤ χ(𝒜^{⊗n})` for `n ≥ 1`. -/
theorem nsmul_channelHolevo_gadc_le_block (γ ν : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * channelHolevo (gadcState γ ν hγ0 hγ1 hν0 hν1) ≤
      channelHolevo (blockChannel (gadcState γ ν hγ0 hγ1 hν0 hν1)
        (gadcState_isChannel γ ν hγ0 hγ1 hν0 hν1) n) :=
  haveI := instNontrivialSpaceQubit
  nsmul_channelHolevo_le_block _ n hn

-- `classicalCapacity_gadc_le` (C(𝒜) ≤ χ(𝒜)) moved to `Native/GADC/Additivity.lean`.

end Native.GADC
