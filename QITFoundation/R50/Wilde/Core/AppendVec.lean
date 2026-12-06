/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.StateSpace

/-!
# The ancilla-append isometry

The map `x ↦ x ⊗ ψ` appends a fixed pure ancilla. Its adjoint composed with
itself is the identity, and its conjugation action appends the corresponding
rank-one density operator (Nielsen & Chuang §2.4.2).

Ported from the supplied Apache-2.0 Wilde.Core.AppendVec source.
-/

open AxQM ContinuousLinearMap
open scoped TensorProduct

namespace Wilde.Core

variable {S T : QSystem}

/-- Append a fixed pure ancilla by the continuous linear map `x ↦ x ⊗ ψ`. -/
noncomputable def appendVec (S : QSystem) {T : QSystem} (ψ : PureState T) :
    S.space →L[ℂ] (S ⊗ T).space :=
  LinearMap.toContinuousLinearMap
    (LinearMap.tmulRightVec (𝕜 := ℂ) (E := S.space) (F := T.space) ψ.vec)

/-- Appending a unit vector is an isometry: `V† V = 1`. -/
theorem adjoint_appendVec_comp_self (ψ : PureState T) :
    adjoint (appendVec S ψ) ∘L appendVec S ψ = 1 := by
  apply ContinuousLinearMap.coe_injective
  change LinearMap.adjoint (LinearMap.tmulRightVec ψ.vec) ∘ₗ
    (LinearMap.tmulRightVec ψ.vec : S.space →ₗ[ℂ] S.space ⊗[ℂ] T.space) = LinearMap.id
  exact LinearMap.adjoint_tmulRightVec_comp_self ψ.normalized

/-- Appending a pure ancilla is conjugation by the append isometry. -/
theorem tmul_pure_op_eq_conj (ρ : State S) (ψ : PureState T) :
    (ρ ⊗ ψ.toState).op = appendVec S ψ ∘L ρ.op ∘L adjoint (appendVec S ψ) := by
  rw [State.tmul_op, PureState.toState_op]
  apply ContinuousLinearMap.coe_injective
  exact (TensorProduct.mapL_toLinearMap ρ.op
    (InnerProductSpace.rankOne ℂ ψ.vec ψ.vec)).trans
      (LinearMap.map_rankOne_eq_conj_tmulRightVec ρ.op.toLinearMap ψ.vec)

end Wilde.Core
