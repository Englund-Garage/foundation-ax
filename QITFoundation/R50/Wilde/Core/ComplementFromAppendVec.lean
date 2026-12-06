/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.Evolution
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.Wilde.Core.AppendVec
import QITFoundation.R50.Wilde.Core.PTraceQ

/-!
# Environment marginal of an ancilla-append dilation

Ported from the supplied Apache-2.0 Wilde.Core.ComplementFromAppendVec source.
The evolved state's environment marginal is the left partial trace of the
isometry-conjugated input (Nielsen & Chuang §2.4.3 and §8.2.3; Wilde §5.2).
-/

open AxQM ContinuousLinearMap
open scoped TensorProduct InnerProductSpace

namespace Wilde.Core

variable {S : QSystem}

/-- The environment marginal of a unitary agreeing with `U` on the ancilla-append
slice is the left partial trace of `U ρ U†`, at any system basis. -/
theorem reducedRight_evolve_of_comp_appendVec {Env : QSystem}
    {ι : Type*} [Fintype ι] (bS : OrthonormalBasis ι ℂ S.space) (ψ : PureState Env)
    {U : S.space →L[ℂ] (S ⊗ Env).space} {V : Evolution (S ⊗ Env)}
    (hVι : V.op ∘L appendVec S ψ = U) (ρ : State S) :
    (V.evolve (ρ ⊗ ψ.toState)).reducedRight.op
      = partialTraceLeftQ bS (U ∘L ρ.op ∘L adjoint U) := by
  have hop : (V.evolve (ρ ⊗ ψ.toState)).op = U ∘L ρ.op ∘L adjoint U := by
    rw [Evolution.evolve_op, tmul_pure_op_eq_conj, ← hVι, ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [State.reducedRight_op, hop]
  apply ContinuousLinearMap.coe_injective
  rw [LinearMap.coe_toContinuousLinearMap, partialTraceLeftQ_coe]
  exact LinearMap.partialTraceLeft_eq_of_basis (stdOrthonormalBasis ℂ S.space) bS _

end Wilde.Core
