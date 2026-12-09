/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock EPnI ladder: bridges between the OpenAI-named twins kept verbatim in
PhotonEntropy.lean (`Native.Fock.EntropyPhotonNumber.entropy_eq_quantumTrace`, `entropy_nonneg`,
`diagonalState_entropy`, `entropy_summable`) and our root-level `Native.Fock.entropy_eq_quantumTrace`,
`entropy_nonneg` (Entropy.lean), `diagonalState_entropy` (Thermal.lean) and `entropy_diag_summable` (Entropy.lean).
Own work.
The central fact: OpenAI's entropy notion (PhotonNumber.Basic, `∑' k, Re ⟨k| cfc (z ↦ -(Re z · log Re z)) ρ |k⟩`) and
our `Native.Fock.entropy` (integrand `Real.negMulLog`) agree. The two integrands are equal as functions
(`neg_mul`), but not definitionally by `rfl` (the name map's `entropy` note row is therefore stated as an equality
of values, proved here). Since our `entropy` is the one both files use, the twin theorems have literally the same
statements up to the `rfl` bridge `EntropyPhotonNumber.numberBasis = numberBasis` / `diagonalState`
(Bridge/SpectralLog.lean), so they are equal as proofs (proof irrelevance). -/
import QITFoundation.R50.Native.Fock.PhotonEntropy
import QITFoundation.R50.Native.Fock.Thermal

namespace Native.Fock

noncomputable section

namespace PhotonEntropyBridge

/-- Our entropy integrand `Real.negMulLog (Re z)` is OpenAI's `-(Re z · log Re z)`. -/
theorem negMulLog_integrand :
    (fun z : ℂ => ((Real.negMulLog z.re : ℝ) : ℂ)) = fun z : ℂ => (-(z.re * Real.log z.re) : ℂ) := by
  funext z
  simp only [Real.negMulLog, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul]

/-- Our `entropy` equals OpenAI's defining formula (PhotonNumber.Basic `entropy`, mapped). -/
theorem entropy_eq_openai {n : ℕ} (ρ : FState n) :
    entropy ρ = ∑' k, (mel (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) ρ.op) k k).re := by
  rw [entropy, negMulLog_integrand]

/-- OpenAI's diagonal summability (`EntropyPhotonNumber.entropy_summable`) is ours (`entropy_diag_summable`). -/
theorem entropy_summable_iff {n : ℕ} (ρ : FState n) :
    Summable (fun k => (mel (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) ρ.op) k k).re) ↔
      Summable (fun k => (mel (cfc (fun z : ℂ => ((Real.negMulLog z.re : ℝ) : ℂ)) ρ.op) k k).re) := by
  rw [negMulLog_integrand]

/-- OpenAI's `entropy_eq_quantumTrace` is ours: same statement (number bases equal by `rfl`), same proof. -/
theorem entropy_eq_quantumTrace_eq :
    @EntropyPhotonNumber.entropy_eq_quantumTrace = @Native.Fock.entropy_eq_quantumTrace := rfl

/-- OpenAI's `entropy_nonneg` is ours. -/
theorem entropy_nonneg_eq : @EntropyPhotonNumber.entropy_nonneg = @Native.Fock.entropy_nonneg := rfl

/-- OpenAI's `diagonalState_entropy` is ours (diagonal states equal by `rfl`). -/
theorem diagonalState_entropy_eq :
    @EntropyPhotonNumber.diagonalState_entropy = @Native.Fock.diagonalState_entropy := rfl

end PhotonEntropyBridge

end

end Native.Fock
