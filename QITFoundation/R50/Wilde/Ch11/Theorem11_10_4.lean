/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.API.Mixture
import AxQM.Postulates.API.TraceDistance
import QITFoundation.Mathlib.TraceNorm
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.SystemIso

/-!
# Trace distance under system isomorphisms

The invariance used in Wilde Theorem 11.10.4 follows from invariance of the
trace norm under isometric conjugation (Nielsen & Chuang §9.2.1).
-/

namespace Wilde.Ch11

open AxQM

/-- The trace distance is invariant under a system isomorphism. -/
theorem traceDistance_congr {S T : QSystem} (e : S ≃ₛ T) (ρ σ : State S) :
    (ρ.congr e).traceDistance (σ.congr e) = ρ.traceDistance σ := by
  rw [State.traceDistance, State.traceDistance, State.congr_op, State.congr_op,
    ← map_sub, ContinuousLinearMap.traceNorm_conjStarAlgEquiv]

end Wilde.Ch11
