import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.QuantumChannel
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import AxQM.Postulates.API.Qubit
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.Wilde.Applications.DephasingDegradable
import QITFoundation.R50.Wilde.Ch13.Corollary13_5_1
import QITFoundation.R50.Wilde.Ch13.Definition13_5_1
import QITFoundation.R50.Wilde.Ch13.Definition13_5_2
import QITFoundation.R50.Wilde.Ch13.InfoTransport
import QITFoundation.R50.Wilde.Ch13.ReferenceExtension
import QITFoundation.R50.Wilde.Ch13.TensorChannelTransport
import QITFoundation.R50.Wilde.Ch13.Theorem13_3_1
import QITFoundation.R50.Wilde.Ch13.TowerBlockBridge
import QITFoundation.R50.Wilde.Ch21.DephasingChannel
import QITFoundation.R50.Wilde.Ch24.Exercise24_7_1CoherentInfo
import QITFoundation.R50.Wilde.Ch24.Theorem24_3_1Le
import QITFoundation.R50.Wilde.Core.Coding.ChannelTransport
import QITFoundation.R50.Wilde.Core.Coding.QuantumCapacity
import QITFoundation.R50.Wilde.Core.Coding.TensorPower

/-!
# Dephasing capacity bound

Ported from the Apache-2.0 formalization of Wilde's text by the same author. Wilde, Quantum Information Theory,
2nd ed., §24.7 (Exercise 24.7.1) with the converse of Theorem 24.3.1 and Corollary 13.5.1.

The conditional theorem carries an explicit degradability hypothesis. The final
`dephasing_quantumCapacity_le` discharges it using the concrete common dilation
in `DephasingDegradable`. Extension existence, tower/block transport, and the
regularization limit are proved here.
-/

namespace Wilde.Applications

open AxQM Wilde.Core.Coding Wilde.Ch13 Filter Topology

/-- Conditional capacity bound, assuming the explicitly named `hdegradable` hypothesis.
This is not the unconditional dephasing converse. -/
theorem dephasing_quantumCapacity_le_of_isDegradable
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdegradable : IsDegradable (Wilde.Ch21.qubitDephasingChannel p hp0 hp1)) :
    quantumCapacity (Wilde.Ch21.qubitDephasingChannel p hp0 hp1)
      (Wilde.Ch21.qubitDephasingChannel_isChannel p hp0 hp1)
      ≤ Real.log 2 - Real.binEntropy (p / 2) := by
  classical
  -- upstream `theorem24_3_1_le` binds `[Nontrivial S.space]`; the qubit's is a non-instance abbrev
  have : Nontrivial qubit.space := instNontrivialSpaceQubit
  let E := Wilde.Ch21.qubitDephasingChannel p hp0 hp1
  let hE := Wilde.Ch21.qubitDephasingChannel_isChannel p hp0 hp1
  have hex := fun k : ℕ => exists_isTensorChannel_of_isChannel (qubit ^⊗ₛ k)
    (isChannel_blockChannel hE k)
  choose NA hNA using hex
  let NR := fun n : ℕ => transportMap
    ((towerIso qubit n).symm.tmul (towerIso qubit n).symm) (NA (n + 1))
  have hNR : ∀ n, IsTensorChannel id (towerBlockChannel E hE n) (NR n) :=
    fun n => isTensorChannel_id_transportMap (towerIso qubit n).symm (hNA (n + 1))
  have hne : ∀ n, Nonempty (PureState
      (iterSystem qubit n ⊗ iterSystem qubit n)) := by
    intro n
    let ψ := (PureState.piTensor fun _ : Fin (n + 1) => qubitBasis 0).congr
      (towerIso qubit n).symm
    exact ⟨ψ.tmul ψ⟩
  have hadd := corollary13_5_1 hE hdegradable (towerBlockChannel E hE)
    (towerBlockChannel_zero hE) (isTensorChannel_towerBlockChannel hE) NR hNR hne
  have hvalue : channelCoherentInfo (NR 0) = Real.log 2 - Real.binEntropy (p / 2) := by
    apply Wilde.Ch24.exercise24_7_1_coherentInfo p hp0 hp1 (NR 0)
    -- `iterSystem qubit 0` is `qubit` only up to iota reduction, so close with `exact`
    have h := hNR 0
    rw [towerBlockChannel_zero] at h
    exact h
  have hblock : ∀ n : ℕ, channelCoherentInfo (NA (n + 1)) =
      ((n : ℝ) + 1) * (Real.log 2 - Real.binEntropy (p / 2)) := by
    intro n
    have h := hadd n
    rw [hvalue] at h
    simpa only [NR, channelCoherentInfo_transportMap] using h
  have hlim : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * channelCoherentInfo (NA k))
      atTop (𝓝 (Real.log 2 - Real.binEntropy (p / 2))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hblock, Nat.cast_succ]
    field_simp
  exact Wilde.Ch24.theorem24_3_1_le E hE NA hNA _ hlim

/-- The capacity upper bound after discharging concrete dephasing degradability. -/
theorem dephasing_quantumCapacity_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Wilde.Core.Coding.quantumCapacity (Wilde.Ch21.qubitDephasingChannel p hp0 hp1)
      (Wilde.Ch21.qubitDephasingChannel_isChannel p hp0 hp1)
      ≤ Real.log 2 - Real.binEntropy (p / 2) :=
  dephasing_quantumCapacity_le_of_isDegradable p hp0 hp1
    (qubitDephasingChannel_isDegradable p hp0 hp1)

end Wilde.Applications
