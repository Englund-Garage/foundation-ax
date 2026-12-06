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
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Ch21.AmplitudeDampingChannel
import QITFoundation.R50.Wilde.Ch24.DegradableSingleLetter
import QITFoundation.R50.Wilde.Core.Coding.QuantumCapacity

/-!
# Quantum-capacity converse for the pure-loss photon qubit (qoptics C1 headline, 2026-10-22)

A beam splitter `U(θ) = exp(θ(a†e − ae†))` with transmissivity `η = cos²θ`, environment in vacuum,
acting on the single-rail photon qubit, IS Wilde's amplitude-damping channel `AD_{sin²θ}`
(`lossQubit_eq_adMat`, matrix identity in the computational basis); for `η ≥ 1/2` that channel is
degradable (`isDegradable_ampDampState_of_le_half`), so its quantum capacity (Wilde's
entanglement-fidelity definition) is at most its single-letter coherent information. UPPER BOUND ONLY.

Ported from upstream-Wilde `Wilde.Applications.QOptics.PureLoss` (Apache-2.0).
-/

open AxQM Matrix

namespace Wilde.Applications.QOptics

theorem sin_sq_le_half_of_half_le_cos_sq (θ : ℝ) (hη : 1 / 2 ≤ Real.cos θ ^ 2) :
    Real.sin θ ^ 2 ≤ 1 / 2 := by
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- **Headline (C1).** -/
theorem quantumCapacity_pureLoss_le (N : ℕ) (θ : ℝ) (hθ : 0 ≤ Real.cos θ)
    (hη : 1 / 2 ≤ Real.cos θ ^ 2)
    {NAs : State (qubit ⊗ qubit) → State (qubit ⊗ qubit)}
    (hNAs : Wilde.Ch13.IsTensorChannel id
      (Wilde.Ch21.ampDampState (Real.sin θ ^ 2) (sq_nonneg _) (Real.sin_sq_le_one θ)) NAs) :
    (∀ ρ : State qubit,
        LinearMap.toMatrix Wilde.Ch21.qb.toBasis Wilde.Ch21.qb.toBasis
            ((Wilde.Ch21.ampDampState (Real.sin θ ^ 2) (sq_nonneg _) (Real.sin_sq_le_one θ) ρ).op
              : qubit.space →ₗ[ℂ] qubit.space)
          = lossQubit N θ (LinearMap.toMatrix Wilde.Ch21.qb.toBasis Wilde.Ch21.qb.toBasis
              (ρ.op : qubit.space →ₗ[ℂ] qubit.space))) ∧
      Wilde.Core.Coding.quantumCapacity
          (Wilde.Ch21.ampDampState (Real.sin θ ^ 2) (sq_nonneg _) (Real.sin_sq_le_one θ))
          (Wilde.Ch21.ampDampState_isChannel _ _ _)
        ≤ Wilde.Ch13.channelCoherentInfo NAs := by
  refine ⟨fun ρ => ?_, ?_⟩
  · rw [lossQubit_eq_adMat N θ hθ]
    exact mat_ampDampState _ _ _ ρ
  · -- upstream-skew: ax-foundations exposes qubit nontriviality as a non-instance `abbrev`
    have : Nontrivial qubit.space := instNontrivialSpaceQubit
    exact Wilde.Ch24.quantumCapacity_le_channelCoherentInfo_of_isDegradable' _ _
      (isDegradable_ampDampState_of_le_half _ (sq_nonneg _)
        (sin_sq_le_half_of_half_le_cos_sq θ hη)) hNAs

end Wilde.Applications.QOptics
