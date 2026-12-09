/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Target 2 (EPnI, Guha–Erkmen–Shapiro 2008, arXiv:0710.5666) and target 3 (Cor. 1.2: thermal-attenuator
minimum output entropy at fixed input entropy).
`epni` is OpenAI's `entropy_photon_number_inequality` (github.com/openai/math @ 1581d4cb, Apache-2.0),
ported with attribution (`PhotonInequality.lean` and its ladder; see NOTICE) and
applied here with its binders reordered; the statements coincide over our root-level definitions.
Cor. 1.2 is stated from the OpenAI preprint "The entropy photon-number inequality", which
is NOT formalized there; its two theorems are our own reductions to the EPnI. -/
import QITFoundation.R50.Native.Fock.ThermalBeam
import QITFoundation.R50.Native.Fock.GInv
import QITFoundation.R50.Native.Fock.PhotonInequality

noncomputable section

namespace Native.Fock

open Set

/-! ## Well-posedness (layer F) -/

/-- Finite energy ⇒ finite entropy (diagonal series of `−ρ log ρ` summable). -/
theorem entropy_summable_of_finiteEnergy {n : ℕ} (ρ : FState n) (h : FiniteEnergy ρ) :
    Summable (fun k => (mel (cfc (fun z : ℂ => ((Real.negMulLog z.re : ℝ) : ℂ)) ρ.op) k k).re) :=
  entropy_diag_summable ρ h

/-- Non-vacuity of `IsBSOutput`: the beam-splitter output exists, is unique, and has finite energy. -/
theorem exists_unique_bsOutput {n : ℕ} (η : ℝ) (hη : η ∈ Icc 0 1) (ρA ρB : FState n)
    (hA : FiniteEnergy ρA) (hB : FiniteEnergy ρB) :
    ∃! ρC : FState n, IsBSOutput η ρA ρB ρC ∧ FiniteEnergy ρC :=
  ⟨EntropyPhotonNumber.beamOutput η hη ρA ρB,
    ⟨EntropyPhotonNumber.beamOutput_spec η hη ρA ρB,
      EntropyPhotonNumber.beamOutput_finiteEnergy η hη hA hB⟩,
    fun _ h => EntropyPhotonNumber.output_unique h.1 (EntropyPhotonNumber.beamOutput_spec η hη ρA ρB)⟩

/-- Non-vacuity of `IsThermal`. -/
theorem exists_thermal (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    ∃ τ : FState n, IsThermal N τ ∧ FiniteEnergy τ :=
  ⟨thermalState n hN, isThermal_thermalState n hN, finiteEnergy_thermalState n hN⟩

/-- `S(τ_N^{⊗n}) = n g(N)`. -/
theorem entropy_thermal {n : ℕ} {N : ℝ} (hN : 0 ≤ N) (τ : FState n) (hτ : IsThermal N τ) :
    entropy τ = n * g N := by
  rw [eq_thermalState hN hτ, entropy_thermalState n hN]

/-! ## Target 2: entropy photon-number inequality -/

/-- The statement of the EPnI (`epni` below), as a proposition, so that its corollaries can be proved
from it now and become unconditional the moment `epni` is proved. -/
def EPnIStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (η : ℝ), η ∈ Icc 0 1 → ∀ (ρA ρB ρC : FState n),
    FiniteEnergy ρA → FiniteEnergy ρB → IsBSOutput η ρA ρB ρC →
      η * gInv (entropy ρA / n) + (1 - η) * gInv (entropy ρB / n) ≤ gInv (entropy ρC / n)

/-- **EPnI** for `n ≥ 1` modes, `η ∈ [0,1]`, finite-energy independent inputs (arbitrary
intra-input multimode entanglement allowed). -/
theorem epni (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη : η ∈ Icc 0 1) (ρA ρB ρC : FState n)
    (hA : FiniteEnergy ρA) (hB : FiniteEnergy ρB) (hC : IsBSOutput η ρA ρB ρC) :
    η * gInv (entropy ρA / n) + (1 - η) * gInv (entropy ρB / n) ≤ gInv (entropy ρC / n) :=
  -- OpenAI's final theorem, ported verbatim up to the name map (PhotonInequality.lean, P405, D17):
  -- same conclusion over the same root-level `FState`, `FiniteEnergy`, `IsBSOutput`, `entropy`, `gInv`;
  -- only the binder order differs.
  EntropyPhotonNumber.entropy_photon_number_inequality n hn ρA ρB ρC hA hB η hη hC

theorem epniStatement : EPnIStatement := epni

/-! ## Target 3: Cor. 1.2, thermal attenuator `ℰ_{η,N_B}^{⊗n}`

Both statements are corollaries of the EPnI: the reductions (`…_of_epni`) applied to `epniStatement`. -/

/-- Cor. 1.2 lower bound from the EPnI: put the thermal environment `τ_{N_B}^{⊗n}` in the second port
(`S(τ)/n = g(N_B)`, so `g⁻¹(S(τ)/n) = N_B`) and apply the increasing `g` to both sides. -/
theorem thermalAttenuator_entropy_ge_of_epni (H : EPnIStatement) (n : ℕ) (hn : 1 ≤ n) (η : ℝ)
    (hη : η ∈ Icc 0 1) {NB : ℝ} (hNB : 0 ≤ NB) (ρ τ ρC : FState n) (hρ : FiniteEnergy ρ)
    (hτ : IsThermal NB τ) (hC : IsBSOutput η ρ τ ρC) :
    g (η * gInv (entropy ρ / n) + (1 - η) * NB) ≤ entropy ρC / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hτE : FiniteEnergy τ := eq_thermalState hNB hτ ▸ finiteEnergy_thermalState n hNB
  have h := H n hn η hη ρ τ ρC hρ hτE hC
  rw [entropy_thermal hNB τ hτ, mul_div_cancel_left₀ _ hn'.ne', gInv_g hNB] at h
  have hlhs : 0 ≤ η * gInv (entropy ρ / n) + (1 - η) * NB :=
    add_nonneg (mul_nonneg hη.1 (gInv_nonneg _)) (mul_nonneg (sub_nonneg.2 hη.2) hNB)
  calc g (η * gInv (entropy ρ / n) + (1 - η) * NB) ≤ g (gInv (entropy ρC / n)) :=
        g_strictMonoOn.monotoneOn hlhs (gInv_nonneg _) h
    _ = entropy ρC / n := g_gInv (div_nonneg (entropy_nonneg _) hn'.le)

/-- Cor. 1.2 exact constrained minimum from the EPnI: the bound of
`thermalAttenuator_entropy_ge_of_epni` is attained by the thermal input `τ_{g⁻¹(s)}^{⊗n}`, whose output
is thermal with mean photon number `η g⁻¹(s) + (1−η) N_B` (`bsOutput_thermal`). -/
theorem thermalAttenuator_minEntropy_of_epni (H : EPnIStatement) (n : ℕ) (hn : 1 ≤ n) (η : ℝ)
    (hη : η ∈ Icc 0 1) {NB s : ℝ} (hNB : 0 ≤ NB) (hs : 0 ≤ s) (τ : FState n) (hτ : IsThermal NB τ) :
    IsLeast {x | ∃ ρ ρC : FState n, FiniteEnergy ρ ∧ entropy ρ = n * s ∧
        IsBSOutput η ρ τ ρC ∧ x = entropy ρC / n}
      (g (η * gInv s + (1 - η) * NB)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ gInv s := gInv_nonneg s
  have hτE : FiniteEnergy τ := eq_thermalState hNB hτ ▸ finiteEnergy_thermalState n hNB
  constructor
  · -- attained by the thermal input `τ_{g⁻¹(s)}`
    set ρ := thermalState n hr
    have hρE : FiniteEnergy ρ := finiteEnergy_thermalState n hr
    obtain ⟨ρC, ⟨hC, -⟩, -⟩ := exists_unique_bsOutput η hη ρ τ hρE hτE
    have hth := ThermalBeam.bsOutput_thermal n η hη hr hNB ρ τ ρC (isThermal_thermalState n hr) hτ hC
    have hN : 0 ≤ η * gInv s + (1 - η) * NB :=
      add_nonneg (mul_nonneg hη.1 hr) (mul_nonneg (sub_nonneg.2 hη.2) hNB)
    refine ⟨ρ, ρC, hρE, ?_, hC, ?_⟩
    · rw [entropy_thermalState, g_gInv hs]
    · rw [entropy_thermal hN ρC hth, mul_div_cancel_left₀ _ hn'.ne']
  · -- lower bound: every admissible output obeys the EPnI bound
    rintro x ⟨ρ, ρC, hρ, hS, hC, rfl⟩
    have := thermalAttenuator_entropy_ge_of_epni H n hn η hη hNB ρ τ ρC hρ hτ hC
    rwa [hS, mul_div_cancel_left₀ _ hn'.ne'] at this

/-- Lower bound: `S(ℰ^{⊗n}(ρ))/n ≥ g(η g⁻¹(S(ρ)/n) + (1−η) N_B)`. -/
theorem thermalAttenuator_entropy_ge (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη : η ∈ Icc 0 1)
    {NB : ℝ} (hNB : 0 ≤ NB) (ρ τ ρC : FState n) (hρ : FiniteEnergy ρ) (hτ : IsThermal NB τ)
    (hC : IsBSOutput η ρ τ ρC) :
    g (η * gInv (entropy ρ / n) + (1 - η) * NB) ≤ entropy ρC / n :=
  thermalAttenuator_entropy_ge_of_epni epniStatement n hn η hη hNB ρ τ ρC hρ hτ hC

/-- Thermal inputs are mapped to thermal outputs: `ℰ^{⊗n}(τ_r) = τ_{ηr+(1−η)N_B}`. -/
theorem bsOutput_thermal (n : ℕ) (η : ℝ) (hη : η ∈ Icc 0 1) {r NB : ℝ} (hr : 0 ≤ r)
    (hNB : 0 ≤ NB) (ρ τ ρC : FState n) (hρ : IsThermal r ρ) (hτ : IsThermal NB τ)
    (hC : IsBSOutput η ρ τ ρC) : IsThermal (η * r + (1 - η) * NB) ρC :=
  ThermalBeam.bsOutput_thermal n η hη hr hNB ρ τ ρC hρ hτ hC

/-- **Cor. 1.2 (exact constrained minimum):** for `s ≥ 0`, the minimum of `S(ℰ^{⊗n}(ρ))/n` over
finite-energy `ρ` with `S(ρ) = n s` is `g(η g⁻¹(s) + (1−η)N_B)`, attained by `τ_{g⁻¹(s)}`. -/
theorem thermalAttenuator_minEntropy (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη : η ∈ Icc 0 1)
    {NB s : ℝ} (hNB : 0 ≤ NB) (hs : 0 ≤ s) (τ : FState n) (hτ : IsThermal NB τ) :
    IsLeast {x | ∃ ρ ρC : FState n, FiniteEnergy ρ ∧ entropy ρ = n * s ∧
        IsBSOutput η ρ τ ρC ∧ x = entropy ρC / n}
      (g (η * gInv s + (1 - η) * NB)) :=
  thermalAttenuator_minEntropy_of_epni epniStatement n hn η hη hNB hs τ hτ

end Native.Fock
