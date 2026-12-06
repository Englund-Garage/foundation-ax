import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.SystemIsoComm
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.Composite

/-!
Product-state transport by the factor swap.
Ported from the Apache-2.0 formalization of Wilde's text by the same author.
-/

namespace Wilde.Core

open AxQM
open scoped TensorProduct

universe u

/-- Swapping the factors of a product state swaps the two states. -/
theorem congr_comm_tmul {A B : QSystem.{u}} (ρ : State A) (σ : State B) :
    (ρ.tmul σ).congr (QSystem.Iso.comm A B) = σ.tmul ρ := by
  apply State.ext
  rw [State.congr_op, State.tmul_op, State.tmul_op, QSystem.Iso.comm_toIsometry]
  exact TensorProduct.commIsometry_conjStarAlgEquiv_mapL ρ.op σ.op

end Wilde.Core
