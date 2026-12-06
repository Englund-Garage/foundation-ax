/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock layer F: the number basis of `FockSpace n`, the bridge from `entropy` to
`QuantumTrace.entropyOperator`, finite energy ⇒ finite entropy, and entropy nonnegativity.
`numberBasis` follows openai/math `OAI.InformationTheory.PhotonNumber.SpectralLog`
(Copyright OpenAI, Apache-2.0, commit 1581d4cb); the
bridge lemmas (`entropyCfc_eq`, `entropy_eq_quantumTrace`) and the specialisation to `FState`
are own work on top of the adapted `QTrace` module. -/
import QITFoundation.R50.Native.Fock.Basic
import QITFoundation.R50.Native.Fock.QTrace
import QITFoundation.R50.Native.Fock.Ensemble

namespace Native.Fock

noncomputable section

open scoped BigOperators ComplexConjugate ENNReal

/-! ## Number basis and the entropy as a quantum trace -/

/-- The number basis `{|k⟩}` of `ℓ²(ℕⁿ)` as a Hilbert basis. -/
def numberBasis (n : ℕ) : HilbertBasis (Occ n) ℂ (FockSpace n) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

@[simp] theorem numberBasis_apply (n : ℕ) (k : Occ n) : numberBasis n k = ket k := by
  classical
  exact ((numberBasis n).repr_symm_single k).symm

theorem trace_one_numberBasis {n : ℕ} (ρ : FState n) :
    HasSum (fun k => (inner ℂ (numberBasis n k) (ρ.op (numberBasis n k))).re) 1 := by
  simpa only [numberBasis_apply, mel] using ρ.trace_one

theorem entropyCfc_eq {n : ℕ} (ρ : FState n) :
    cfc (fun z : ℂ => ((Real.negMulLog z.re : ℝ) : ℂ)) ρ.op =
      QuantumTrace.entropyOperator ρ.op := by
  rw [QuantumTrace.entropyOperator_eq_complex ρ.pos.isSymmetric]
  congr 1
  funext z
  simp [Real.negMulLog_def]

theorem entropy_eq_quantumTrace {n : ℕ} (ρ : FState n) :
    entropy ρ = ∑' k, (inner ℂ (numberBasis n k)
      (QuantumTrace.entropyOperator ρ.op (numberBasis n k))).re := by
  rw [← entropyCfc_eq]
  simp only [entropy, mel, numberBasis_apply]

/-- Finite energy ⇒ the diagonal series of `−ρ log ρ` is summable. -/
theorem entropy_diag_summable {n : ℕ} (ρ : FState n) (h : FiniteEnergy ρ) :
    Summable (fun k => (mel (cfc (fun z : ℂ => ((Real.negMulLog z.re : ℝ) : ℂ)) ρ.op) k k).re) := by
  have hE : Summable (fun k : Occ n =>
      (∑ j, (k j : ℝ)) * (inner ℂ (numberBasis n k) (ρ.op (numberBasis n k))).re) := by
    simpa only [FiniteEnergy, photons, Nat.cast_sum, numberBasis_apply, mel] using h
  have hh := QuantumTrace.entropy_summable_finite_energy (numberBasis n) ρ.pos
    (trace_one_numberBasis ρ) hE
  simpa only [entropyCfc_eq, numberBasis_apply, mel] using hh

theorem entropy_nonneg {n : ℕ} (ρ : FState n) : 0 ≤ entropy ρ := by
  rw [entropy_eq_quantumTrace]
  exact QuantumTrace.entropy_nonneg (numberBasis n) ρ.pos (trace_one_numberBasis ρ)

end

end Native.Fock
