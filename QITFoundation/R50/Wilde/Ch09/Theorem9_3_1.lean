/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Postulates.API.Affinity
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.Fidelity
import QITFoundation.R50.QA.Postulates.StateSpace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import ToMathlib.Analysis.InnerProductSpace.PowersStormer
import ToMathlib.Analysis.InnerProductSpace.TraceNorm
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import QITFoundation.Mathlib.TraceNormTensor
import AxQM.Postulates.API.Mixture
import AxQM.Postulates.API.TraceDistance
import QITFoundation.Mathlib.TraceNorm
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.Polar
import QITFoundation.R50.Wilde.Core.PartialTraceMonotone

/-!
# Wilde Theorem 9.3.1: fidelity and trace distance

Here `State.fidelity` is amplitude fidelity, whereas Wilde's fidelity is its square.
The trace distance already includes the factor one half. The lower bound follows
from affinity and Powers–Størmer; the imported upper bound uses optimal
purifications and contraction under partial trace.
-/

open AxQM

namespace Wilde.Ch09

variable {S : QSystem}

/-- Wilde Theorem 9.3.1, lower bound for arbitrary states. -/
theorem one_sub_fidelity_le_traceDistance (ρ σ : State S) :
    1 - ρ.fidelity σ ≤ ρ.traceDistance σ :=
  le_trans (sub_le_sub_left (State.affinity_le_fidelity ρ σ) 1)
    (State.one_sub_affinity_le_traceDistance ρ σ)

/-- Wilde Theorem 9.3.1 for arbitrary states, in amplitude-fidelity convention. -/
theorem one_sub_fidelity_le_traceDistance_le_sqrt_of_state (ρ σ : State S) :
    1 - ρ.fidelity σ ≤ ρ.traceDistance σ ∧
      ρ.traceDistance σ ≤ Real.sqrt (1 - (ρ.fidelity σ) ^ 2) :=
  ⟨one_sub_fidelity_le_traceDistance ρ σ,
    Wilde.Core.traceDistance_le_sqrt_one_sub_fidelity_sq ρ σ⟩

end Wilde.Ch09
