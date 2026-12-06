/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import QITFoundation.R50.Mathlib.Algebra.Group.Defs

/-! # Wilde Exercise 4.7.1: dephasing probabilities

The Pauli probabilities are `1-p` for the identity and `p` for `Z`.
-/

namespace Wilde.Ch04

/-- The dephasing channel as a Pauli channel: `I` with probability `1-p`, `Z` with
probability `p`. -/
def dephasingProb (p : ℝ) : Fin 4 → ℝ := ![1 - p, 0, 0, p]

theorem dephasingProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ i, 0 ≤ dephasingProb p i := by
  intro i
  fin_cases i <;> simp [dephasingProb, sub_nonneg.mpr hp1, hp0]

theorem dephasingProb_sum (p : ℝ) : ∑ i, dephasingProb p i = 1 := by
  simp [dephasingProb, Fin.sum_univ_four]

end Wilde.Ch04
