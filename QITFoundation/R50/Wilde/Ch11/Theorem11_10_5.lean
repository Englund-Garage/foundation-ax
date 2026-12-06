/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Wilde.Ch11.Theorem11_10_3
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace Wilde.Ch11

/-- The AFW correction term is continuous on the whole real line. -/
theorem continuous_g2 : Continuous g2 := by
  have h1 : Continuous fun x : ℝ => (1 + x) * Real.log (1 + x) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  exact h1.sub Real.continuous_mul_log

end Wilde.Ch11
