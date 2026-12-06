/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.Positive
import QITFoundation.Mathlib.QuantumRelativeEntropy

/-!
# Wilde.Core — normalising a positive operator to a state

A positive operator with positive trace becomes a density operator when divided by its trace
(Wilde, *Quantum Information Theory*, Def. 4.1.3; Nielsen & Chuang §2.4.2, Thm. 2.5). `State`
demands `IsDensityOp` (positive **and** unit trace), so a computation that produces an
unnormalised positive operator (a channel branch, a conditional state) needs this step to continue
at the `State` tier.

**The zero-trace branch is deliberately left to the caller.** A zero weight makes the branch vanish
but leaves the *state* undefined, so a caller restricts the index set to the positive weights; the
hypothesis `0 < t` keeps that obligation visible instead of hiding it behind a junk value.

Stated for a real `t` rather than for `(trace P)⁻¹` directly: `ℂ` is only partially ordered, and
the real-scalar companion `IsPositive.smul_real_of_nonneg` is the lemma that applies.
`trace_eq_ofReal_re_of_isPositive` produces that real `t` from a positive operator.

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Core/StateNormalise.lean` (Apache-2.0). The proof
of `trace_eq_ofReal_re_of_isPositive` is new: upstream Mathlib has
`LinearMap.IsPositive.trace_nonneg` (`0 ≤ tr P` in `ℂ`'s order), so the imaginary part vanishes by
`Complex.nonneg_iff` and no spectral expansion is needed.
-/

open AxQM ContinuousLinearMap
open scoped ComplexOrder

noncomputable section

namespace Wilde.Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

-- The source's `variable` block puts `[FiniteDimensional ℂ E] [CompleteSpace E]` in this header;
-- they are kept for header conformance although this proof does not need them.
set_option linter.unusedSectionVars false in
/-- **The trace of a positive operator is the cast of its real part.**

The extraction step a caller needs before `State.ofPositive` applies: that constructor is
parametrised by a *real* `t` with `trace P = (t : ℂ)`, and this produces the `t`. -/
theorem trace_eq_ofReal_re_of_isPositive {P : E →L[ℂ] E} (hP : P.IsPositive) :
    LinearMap.trace ℂ E (P : E →ₗ[ℂ] E)
      = ((RCLike.re (LinearMap.trace ℂ E (P : E →ₗ[ℂ] E)) : ℝ) : ℂ) := by
  have him : 0 = (LinearMap.trace ℂ E (P : E →ₗ[ℂ] E)).im :=
    (Complex.nonneg_iff.mp hP.toLinearMap.trace_nonneg).2
  exact Complex.ext (by simp) (by simpa using him.symm)

-- `[CompleteSpace E]` is kept for header conformance with the source (see above).
set_option linter.unusedSectionVars false in
/-- **A positive operator, divided by its (positive) trace, is a density operator.** -/
theorem isDensityOp_smul_of_trace (P : E →L[ℂ] E) (hP : P.IsPositive) {t : ℝ} (ht : 0 < t)
    (htr : LinearMap.trace ℂ E (P : E →ₗ[ℂ] E) = (t : ℂ)) :
    (((t⁻¹ : ℝ)) • P).IsDensityOp := by
  constructor
  · exact hP.smul_real_of_nonneg (le_of_lt (inv_pos.mpr ht))
  · rw [← Complex.coe_smul, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, htr]
    push_cast
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp

/-- **The normalised state of a positive operator with positive trace.**

It lets a computation that produces an unnormalised positive operator continue at the `State`
tier. The zero-trace branch is the caller's obligation (see the module docstring). -/
def State.ofPositive {S : QSystem} (P : S.space →L[ℂ] S.space) (hP : P.IsPositive) {t : ℝ}
    (ht : 0 < t) (htr : LinearMap.trace ℂ S.space (P : S.space →ₗ[ℂ] S.space) = (t : ℂ)) :
    State S where
  op := ((t⁻¹ : ℝ)) • P
  isDensity := isDensityOp_smul_of_trace P hP ht htr

@[simp]
theorem State.ofPositive_op {S : QSystem} (P : S.space →L[ℂ] S.space) (hP : P.IsPositive) {t : ℝ}
    (ht : 0 < t) (htr : LinearMap.trace ℂ S.space (P : S.space →ₗ[ℂ] S.space) = (t : ℂ)) :
    (State.ofPositive P hP ht htr).op = ((t⁻¹ : ℝ)) • P := rfl

/-- **The normalised state's operator, with a COMPLEX scalar.**

`State.ofPositive_op` gives `((t⁻¹ : ℝ)) • P`, a *real* smul. Callers that combine it with a
`ℂ`-scalar (convex combinations stated over `ℂ`) need the `ℂ`-smul form; this is the bridge. -/
theorem State.ofPositive_op_complex {S : QSystem} (P : S.space →L[ℂ] S.space) (hP : P.IsPositive)
    {t : ℝ} (ht : 0 < t)
    (htr : LinearMap.trace ℂ S.space (P : S.space →ₗ[ℂ] S.space) = (t : ℂ)) :
    (State.ofPositive P hP ht htr).op = (((t : ℂ))⁻¹) • P := by
  rw [State.ofPositive_op, ← Complex.coe_smul, Complex.ofReal_inv]

end Wilde.Core
