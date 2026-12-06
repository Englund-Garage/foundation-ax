/- Port of the supplied upstream-Wilde Apache-2.0 source (qoptics C1, 2026-10-22); Wilde §13.5 (Definition
13.5.2, degradable channels) and §21.6 / N&C §8.3.5 and Exercise 8.20 (amplitude damping and its
Figure-8.13 circuit dilation). -/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Algebra.Order.Floor.Defs
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Concrete.AmplitudeDampingChannel
import QITFoundation.R50.QA.Concrete.AmplitudeDampingCircuit
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.Wilde.Applications.QOptics.AmpDampMatrix
import QITFoundation.R50.Wilde.Ch13.Definition13_5_2
import QITFoundation.R50.Wilde.Ch21.AmplitudeDampingChannel
import QITFoundation.R50.Wilde.Ch24.AmpDampAntidegradable
import QITFoundation.R50.Wilde.Core.AmpDampComplementary
import QITFoundation.R50.Wilde.Core.AppendVec
import QITFoundation.R50.Wilde.Core.CQEntropy
import QITFoundation.R50.Wilde.Core.ChannelDilationUnitary
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.ComplementFromAppendVec
import QITFoundation.R50.Wilde.Core.Complementary
import QITFoundation.R50.Wilde.Core.PTraceQ

/-!
# Amplitude damping is degradable for `γ ≤ 1/2` (qoptics C1, 2026-10-22)

The State-tier complement of `AD_γ` for EVERY `γ ∈ [0,1]` (the tree had only `γ = 1/2`): the corpus's
Figure-8.13 circuit dilation at angle `θ` has system marginal `AD_{sin²(θ/2)}` and environment marginal
`AD_{cos²(θ/2)}` (`Wilde.Core.partialTraceLeft_ampDampCircuitDilation_conj`); we transport both to the
State tier exactly as `Wilde.Ch24.isComplementary_ampDampState_half_self` does at `θ = π/2` (one common
unitary dilation for system and environment, the pattern also used by the dephasing converse,
`demo/dephasing-converse-20261022` @ a1cf49c13). Degradability then follows from the composition law:
`AD_{(1−2γ)/(1−γ)} ∘ AD_γ = AD_{1−γ}`.
-/

open AxQM AxQM.Concrete ContinuousLinearMap Wilde.Ch21

namespace Wilde.Applications.QOptics
noncomputable section

theorem ampDampState_congr {a b : ℝ} (h : a = b) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : ampDampState a ha0 ha1 = ampDampState b hb0 hb1 := by
  subst h; rfl

/-- The circuit dilation at angle `θ` as a continuous map `qubit → qubit ⊗ qubit`. -/
def adDilation (θ : ℝ) : qubit.space →L[ℂ] (qubit ⊗ qubit).space :=
  LinearMap.toContinuousLinearMap
    (show qubit.space →ₗ[ℂ] (qubit ⊗ qubit).space from ampDampCircuitDilation qb θ)

theorem adjoint_adDilation_comp_self (θ : ℝ) : adjoint (adDilation θ) ∘L adDilation θ = 1 := by
  apply ContinuousLinearMap.coe_injective
  rw [ContinuousLinearMap.toLinearMap_comp, adDilation, ← LinearMap.adjoint_toContinuousLinearMap,
    LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap]
  exact Wilde.Ch24.adjoint_ampDampCircuitDilation_comp_self θ

theorem sin_sq_half_nonneg (θ : ℝ) : 0 ≤ Real.sin (θ / 2) ^ 2 := sq_nonneg _
theorem sin_sq_half_le_one (θ : ℝ) : Real.sin (θ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
theorem cos_sq_half_nonneg (θ : ℝ) : 0 ≤ Real.cos (θ / 2) ^ 2 := sq_nonneg _
theorem cos_sq_half_le_one (θ : ℝ) : Real.cos (θ / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _

/-- System marginal of the angle-`θ` dilation. -/
theorem ampDampState_op_eq_partialTraceRightQ (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi)
    (ρ : State qubit) :
    (ampDampState (Real.sin (θ / 2) ^ 2) (sin_sq_half_nonneg θ) (sin_sq_half_le_one θ) ρ).op
      = Wilde.Core.partialTraceRightQ qb (adDilation θ ∘L ρ.op ∘L adjoint (adDilation θ)) := by
  apply ContinuousLinearMap.coe_injective
  rw [Wilde.Core.partialTraceRightQ_coe]
  show (ContinuousLinearMap.krausSumₗ (adKraus (Real.sin (θ / 2) ^ 2)) ρ.op :
    qubit.space →ₗ[ℂ] qubit.space) = _
  rw [Wilde.Ch24.coe_krausSumₗ_adKraus,
    ← ampDampCircuit_reduced_eq_ampDampChannel qb θ h0 hπ, ampDampCircuitChannel]
  congr 1

/-- Environment marginal of the angle-`θ` dilation: amplitude damping at `cos²(θ/2)`. -/
theorem partialTraceLeftQ_adDilation_conj (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi)
    (ρ : State qubit) :
    Wilde.Core.partialTraceLeftQ qb (adDilation θ ∘L ρ.op ∘L adjoint (adDilation θ))
      = (ampDampState (Real.cos (θ / 2) ^ 2) (cos_sq_half_nonneg θ) (cos_sq_half_le_one θ) ρ).op := by
  apply ContinuousLinearMap.coe_injective
  rw [Wilde.Core.partialTraceLeftQ_coe]
  show _ = (ContinuousLinearMap.krausSumₗ (adKraus (Real.cos (θ / 2) ^ 2)) ρ.op :
    qubit.space →ₗ[ℂ] qubit.space)
  rw [Wilde.Ch24.coe_krausSumₗ_adKraus,
    ← Wilde.Core.partialTraceLeft_ampDampCircuitDilation_conj qb θ h0 hπ]
  congr 1

/-- **One common unitary dilation**: `AD_{sin²(θ/2)}` and `AD_{cos²(θ/2)}` are complementary. -/
theorem isComplementary_ampDampState_sin_cos (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    Wilde.Core.IsComplementary
      (ampDampState (Real.sin (θ / 2) ^ 2) (sin_sq_half_nonneg θ) (sin_sq_half_le_one θ))
      (ampDampState (Real.cos (θ / 2) ^ 2) (cos_sq_half_nonneg θ) (cos_sq_half_le_one θ)) := by
  obtain ⟨V, hV⟩ := Wilde.Core.exists_evolution_comp_appendVec (Wilde.Core.basisPure qb 0)
    (adDilation θ) (adjoint_adDilation_comp_self θ)
  refine ⟨V, Wilde.Core.basisPure qb 0, fun ρ => ?_, fun ρ => ?_⟩
  · exact Wilde.Core.dilatedChannel_of_comp_appendVec qb (Wilde.Core.basisPure qb 0) hV _
      (fun ρ => ampDampState_op_eq_partialTraceRightQ θ h0 hπ ρ) ρ
  · apply State.ext
    rw [Wilde.Core.reducedRight_evolve_of_comp_appendVec qb (Wilde.Core.basisPure qb 0) hV ρ,
      partialTraceLeftQ_adDilation_conj θ h0 hπ]

/-- **The complement of `AD_γ` is `AD_{1−γ}`**, at the State tier, for every `γ ∈ [0,1]`. -/
theorem isComplementary_ampDampState (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    Wilde.Core.IsComplementary (ampDampState γ h0 h1)
      (ampDampState (1 - γ) (by linarith) (by linarith)) := by
  set θ := 2 * Real.arcsin (Real.sqrt γ) with hθ
  have hs : Real.sin (θ / 2) = Real.sqrt γ := by
    rw [hθ, mul_div_cancel_left₀ _ (two_ne_zero)]
    exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg γ])
      (Real.sqrt_le_one.mpr h1)
  have hs2 : Real.sin (θ / 2) ^ 2 = γ := by rw [hs, Real.sq_sqrt h0]
  have hc2 : Real.cos (θ / 2) ^ 2 = 1 - γ := by rw [Real.cos_sq', hs2]
  have hθ0 : 0 ≤ θ := by
    rw [hθ]; have := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg γ); linarith
  have hθπ : θ ≤ Real.pi := by
    rw [hθ]; have := Real.arcsin_le_pi_div_two (Real.sqrt γ); linarith
  have H := isComplementary_ampDampState_sin_cos θ hθ0 hθπ
  rwa [ampDampState_congr hs2, ampDampState_congr hc2] at H

/-- **Amplitude damping is degradable for `γ ≤ 1/2`** (beam-splitter transmissivity `η = 1−γ ≥ 1/2`),
with degrading map `AD_{(1−2γ)/(1−γ)}`. -/
theorem isDegradable_ampDampState_of_le_half (γ : ℝ) (h0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) :
    Wilde.Ch13.IsDegradable (ampDampState γ h0 (by linarith)) := by
  have h1 : γ ≤ 1 := by linarith
  have hpos : 0 < 1 - γ := by linarith
  set g' := (1 - 2 * γ) / (1 - γ) with hg'
  have hg0 : 0 ≤ g' := div_nonneg (by linarith) hpos.le
  have hg1 : g' ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hcomp : 1 - (1 - g') * (1 - γ) = 1 - γ := by
    rw [hg']; field_simp; ring
  refine ⟨qubit, ampDampState (1 - γ) (by linarith) (by linarith), ampDampState g' hg0 hg1,
    isComplementary_ampDampState γ h0 h1,
    Wilde.Core.isChannelTo_of_isChannel (ampDampState_isChannel g' hg0 hg1), fun ρ => ?_⟩
  rw [ampDampState_comp g' γ hg0 hg1 h0 h1 (by rw [hcomp]; linarith) (by rw [hcomp]; linarith) ρ,
    ampDampState_congr hcomp]

end
end Wilde.Applications.QOptics
