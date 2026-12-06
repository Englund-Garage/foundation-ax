/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native Fock EPnI ladder: bridges between the OpenAI-named twins kept verbatim in
SpectralLog.lean (`Native.Fock.EntropyPhotonNumber.numberBasis`, `diagonalState`, `thermalState`, and
`Native.Fock.QuantumTrace.thermalWeight` from QTrace.lean) and our root-level `Native.Fock.numberBasis`
(Entropy.lean), `diagonalState`, `thermalWeight`, `thermalState` (Thermal.lean). Own work. The number bases and diagonal states are definitionally equal; the thermal weights agree for `N ≥ 0`
(`(N+1)⁻¹ (N/(N+1))^m = N^m/(N+1)^(m+1)`), so OpenAI's thermal state (defined for `N > 0`) is ours. -/
import QITFoundation.R50.Native.Fock.SpectralLog

namespace Native.Fock

noncomputable section

namespace SpectralLogBridge

/-- OpenAI's number basis is ours. -/
theorem numberBasis_eq (n : ℕ) : EntropyPhotonNumber.numberBasis n = numberBasis n := rfl

/-- OpenAI's diagonal state is ours (same data, same proofs up to proof irrelevance). -/
theorem diagonalState_eq {n : ℕ} (p : Occ n → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) :
    EntropyPhotonNumber.diagonalState p hp hs = diagonalState p hp hs := rfl

/-- The thermal weights agree for `N ≥ 0` (OpenAI's is the geometric form `(N+1)⁻¹ (N/(N+1))^m`). -/
theorem thermalWeight_eq (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    QuantumTrace.thermalWeight n N = thermalWeight n N := by
  funext k
  simp only [QuantumTrace.thermalWeight, thermalWeight, thermal1_eq hN]

/-- OpenAI's thermal state (defined for `N > 0`) is our `τ_N^{⊗n}`. -/
theorem thermalState_eq (n : ℕ) {N : ℝ} (hN : 0 < N) :
    EntropyPhotonNumber.thermalState n N hN = thermalState n hN.le := by
  have h := thermalWeight_eq n hN.le
  unfold EntropyPhotonNumber.thermalState thermalState
  rw [diagonalState_eq]
  congr 1

/-- Hence OpenAI's thermal state is thermal in our sense. -/
theorem isThermal_thermalState (n : ℕ) {N : ℝ} (hN : 0 < N) :
    IsThermal N (EntropyPhotonNumber.thermalState n N hN) := by
  rw [thermalState_eq]
  exact Native.Fock.isThermal_thermalState n hN.le

end SpectralLogBridge

end

end Native.Fock
