import ToMathlib.Analysis.InnerProductSpace.EntanglementFidelity
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Wilde.Core.Coding.QuantumCode
import QITFoundation.R50.Wilde.Core.Coding.TensorPower

/-! # Entanglement fidelity of a quantum code

Ported from the Wilde formalization (Apache-2.0). The input state remains a parameter:
this definition makes no choice of capacity criterion. The overall channel's
Kraus family is selected classically, and fidelity is the sum of squared trace
norms from Nielsen and Chuang Eq. (9.135). No independence-of-choice theorem
is asserted here.
-/

namespace Wilde.Core.Coding

open AxQM ContinuousLinearMap Wilde.Core

variable {S : QSystem} {E : State S → State S} {hE : IsChannel E} {n : ℕ} {Q : QSystem}

/-- Entanglement fidelity at `ρ` of the code's overall operation, using a chosen Kraus family. -/
noncomputable def QuantumCode.entFidelity (c : QuantumCode E hE n Q) (ρ : State Q) : ℝ :=
  ContinuousLinearMap.entanglementFidelity ρ.op
    (Classical.choose (exists_kraus_of_isChannel c.isChannel_overall))

/-- Fidelity is nonnegative, being a sum of squared norms. -/
theorem QuantumCode.entFidelity_nonneg (c : QuantumCode E hE n Q) (ρ : State Q) :
    0 ≤ QuantumCode.entFidelity c ρ :=
  ContinuousLinearMap.entanglementFidelity_nonneg _ _

end Wilde.Core.Coding
