/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.InnerProductSpace.Spectrum
import AxQM.Postulates.Observable

/-!
# Observables

An observable is a Hermitian (self-adjoint) operator on the state space, and its expectation in the
pure state `ψ` is `⟨ψ|A|ψ⟩` (Nielsen & Chuang §2.2.5, eq. for `E(M)`; Wilde §3.4 and §3.4.1,
eq. (3.84)).
-/

open scoped InnerProductSpace
open ContinuousLinearMap

namespace AxQM

variable {S : QSystem}

-- provenance: connects the Mathlib body above to the textbook form (Mathlib's `inner_re_symm`).
/-- The expectation is the textbook `⟨ψ|A|ψ⟩ = re ⟪ψ, A ψ⟫` (N&C §2.2.5; Wilde eq. (3.84)). -/
theorem PureState.expectation_eq_re_inner (ψ : PureState S) (A : Observable S) :
    ψ.expectation A = RCLike.re ⟪ψ.vec, A.op ψ.vec⟫_ℂ :=
  rfl

-- provenance: N&C §2.4.1 (the density operator |ψ⟩⟨ψ| reproduces ⟨ψ|A|ψ⟩); new.
/-- For a pure state the two expectations agree: `tr(|ψ⟩⟨ψ| A) = ⟨ψ|A|ψ⟩`. -/
theorem PureState.toState_expectation (ψ : PureState S) (A : Observable S) :
    ψ.toState.expectation A = ψ.expectation A := by
  rw [PureState.expectation_eq_re_inner, State.expectation]
  change RCLike.re (LinearMap.trace ℂ S
    ((InnerProductSpace.rankOne ℂ ψ.vec ψ.vec ∘L A.op : S →L[ℂ] S) : S →ₗ[ℂ] S)) = _
  rw [InnerProductSpace.rankOne_comp, InnerProductSpace.trace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

end AxQM
