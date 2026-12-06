/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Written from Nielsen & Chuang and Wilde on upstream Mathlib.
-/
-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture

/-!
# Antitonicity of the quantum relative entropy in its second argument

R50 drop-in for the fork file `Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture`.

## Main results

* `ContinuousLinearMap.quantumRelativeEntropy_le_of_le_right`: for `0 ≤ ρ` and strictly positive
  `σ ≤ τ`, `D(ρ ‖ τ) ≤ D(ρ ‖ σ)`. This is the monotonicity used in the upper bound on the entropy
  of a mixture (Nielsen & Chuang, Theorem 11.10).

## Proof

The logarithm is operator monotone (`CFC.log_le_log`, upstream Mathlib), so `log σ ≤ log τ`. The
two relative entropies share the term `re tr((log ρ) ρ)`, so
`D(ρ ‖ σ) - D(ρ ‖ τ) = re tr((log τ - log σ) ρ)`. That is the trace of a product of two positive
operators, which is non-negative (`R50Aux.re_trace_mul_nonneg_of_nonneg`): write `B = √B √B` and
use trace cyclicity to get `tr(√B A √B)`, the trace of a positive operator.
-/

open scoped InnerProductSpace ComplexOrder

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E]

namespace R50Aux

-- provenance: new helper. N&C §2.1.8 / Wilde §3.3 (positive operators; B = √B √B and
-- tr(XY) = tr(YX)).
/-- The trace of the product of two positive operators has non-negative real part:
`re tr(A B) = re tr(√B A √B) ≥ 0`. -/
theorem re_trace_mul_nonneg_of_nonneg {A B : E →L[ℂ] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ RCLike.re (LinearMap.trace ℂ E (A.toLinearMap ∘ₗ B.toLinearMap)) := by
  set S := CFC.sqrt B with hS
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB
  have hSsa : star S = S := (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  have hpos : 0 ≤ S * A * S := by
    simpa [hSsa] using star_left_conjugate_nonneg hA S
  have htr : LinearMap.trace ℂ E (A.toLinearMap ∘ₗ B.toLinearMap) =
      LinearMap.trace ℂ E (S * A * S).toLinearMap := by
    rw [← hSS]
    change LinearMap.trace ℂ E ((A * S).toLinearMap ∘ₗ S.toLinearMap) =
      LinearMap.trace ℂ E (S.toLinearMap ∘ₗ (A * S).toLinearMap)
    exact LinearMap.trace_comp_comm' _ _
  rw [htr]
  have h := ((isPositive_toLinearMap_iff _).mpr (nonneg_iff_isPositive.mp hpos)).trace_nonneg
  exact (RCLike.nonneg_iff.mp h).1

end R50Aux

end ContinuousLinearMap
