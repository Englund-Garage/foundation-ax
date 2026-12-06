/- Copyright (c) 2026 Dirk Englund. Released under the MIT licence (see LICENSE).
Native GADC layer: hard direction: matrix-level entropy and states, used by the
zero-block entropy inequality. Design follows openai/math `OAI.InformationTheory.AmplitudeDamping.Model`
(Apache-2.0, commit 1581d4cb), consulted as a reference (see NOTICE). -/
import Mathlib
import QITFoundation.R50.Native.GADC.Scalar

/-!
# Matrix entropy

* `Native.GADC.Mat.entropy P = Re Tr(-P log P)` via the continuous functional calculus.
* `Native.GADC.Mat.IsState P`: positive semidefinite with unit trace.
-/

noncomputable section

namespace Native.GADC.Mat

open scoped ComplexOrder

universe u

/-- The spectral entropy `-Tr(P log P)` (with `0 log 0 = 0`). -/
def entropy {ι : Type u} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (cfc Real.negMulLog P)).re

/-- A density matrix. -/
def IsState {ι : Type u} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : Prop :=
  P.PosSemidef ∧ Matrix.trace P = 1

/-- The GADC profile under the reference's short name. -/
abbrev g : ℝ → ℝ := gdet

end Native.GADC.Mat
