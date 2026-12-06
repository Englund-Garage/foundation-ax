import AxQM.Postulates.API.MaximallyMixed
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.Evolution
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Wilde.Core.Coding.QuantumCode
import QITFoundation.R50.Wilde.Core.Coding.QuantumFidelity

/-! # Achievable rates and the quantum capacity

Ported from the Wilde formalization (Apache-2.0). A rate `R` (nats per channel use) is achievable when a family of
quantum codes, protecting systems of dimension growing like `exp (R m)`, has entanglement fidelity at
the maximally mixed state tending to `1`; the quantum capacity is the supremum of the achievable
rates (Wilde, Quantum Information Theory, Ch. 24).

The fidelity criterion (maximally mixed input) is a definitional choice. Wilde's own `(n, Q, ε)`
condition is the diamond-norm worst case; their equivalence is a theorem not proved here.

The protected systems `Q m` live in the same universe as `S`, so that the capacity carries no
universe parameter of its own. For a useless channel the achievable set may be empty (every
protected system is `Nontrivial`), in which case `quantumCapacity` is `sSup ∅ = 0`.
-/

namespace Wilde.Core.Coding

open AxQM ContinuousLinearMap Wilde.Core Filter Topology

universe u

variable {S : QSystem.{u}} {E : State S → State S} {hE : IsChannel E} {n : ℕ} {Q : QSystem}

/-- The code's entanglement fidelity **at the maximally mixed state** of the protected system. The
`Nontrivial` witness is an explicit argument so that it can be supplied inside the existential below. -/
noncomputable def QuantumCode.fidelityMaxMix (c : QuantumCode E hE n Q)
    (h : Nontrivial Q.space) : ℝ :=
  QuantumCode.entFidelity c (@maximallyMixedState Q h)

/-- **A rate `R` (in nats per channel use) is achievable for quantum communication over `E`**: there is a
family of quantum codes, one per block length `m`, protecting systems whose dimension grows at rate `R`,
whose fidelity at the maximally mixed state tends to `1`. -/
def IsQuantumAchievableRate (E : State S → State S) (hE : IsChannel E) (R : ℝ) : Prop :=
  ∃ (Q : ℕ → QSystem.{u}) (hQ : ∀ m, Nontrivial (Q m).space)
    (c : (m : ℕ) → QuantumCode E hE m (Q m)),
    Tendsto (fun m => QuantumCode.fidelityMaxMix (c m) (hQ m)) atTop (𝓝 1) ∧
    Tendsto (fun m => Real.log ((Q m).dim : ℝ) / (m : ℝ)) atTop (𝓝 R)

/-- **The quantum capacity of `E`**: the supremum of the achievable rates. -/
noncomputable def quantumCapacity (E : State S → State S) (hE : IsChannel E) : ℝ :=
  sSup {R | IsQuantumAchievableRate E hE R}

end Wilde.Core.Coding
