/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.Interchange
import ToMathlib.Analysis.InnerProductSpace.TensorProductInterchange
import AxQM.Postulates.API.InterchangeMarginal
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.API.ReducedStateComm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import QITFoundation.R50.QA.Postulates.API.SystemIsoCongrTmul

/-! # Interchange and the right marginal

The regrouping used in Wilde, Quantum Information Theory, second edition,
§13.4, Theorem 13.4.1: swapping the output blocks of interchange is equivalent
to swapping within both input blocks before interchange.
-/

open scoped TensorProduct

namespace Wilde.Core

open AxQM

variable {E F G H : QSystem}

/-- Swapping after interchange equals interchange after swapping in each input block. -/
theorem interchange_trans_comm (E F G H : QSystem) :
    (QSystem.Iso.interchange E F G H).trans (QSystem.Iso.comm (E ⊗ G) (F ⊗ H))
      = ((QSystem.Iso.comm E F).tmul (QSystem.Iso.comm G H)).trans
          (QSystem.Iso.interchange F E H G) := by
  refine congrArg QSystem.Iso.mk ?_
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext_fourfold'
  intro a b c d
  show ((QSystem.Iso.interchange E F G H).toIsometry.trans
        (QSystem.Iso.comm (E ⊗ G) (F ⊗ H)).toIsometry)
        ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))
      = ((TensorProduct.congrIsometry (QSystem.Iso.comm E F).toIsometry
          (QSystem.Iso.comm G H).toIsometry).trans
          (QSystem.Iso.interchange F E H G).toIsometry)
        ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d))
  rfl

/-- The right marginal of a regrouped product is the product of right marginals. -/
theorem reducedRight_congr_interchange_tmul (ρ : State (E ⊗ F)) (σ : State (G ⊗ H)) :
    ((ρ.tmul σ).congr (QSystem.Iso.interchange E F G H)).reducedRight
      = ρ.reducedRight.tmul σ.reducedRight := by
  rw [State.reducedRight_congr_comm, ← State.congr_trans, interchange_trans_comm,
    State.congr_trans, State.congr_tmul, State.reducedLeft_congr_interchange_tmul,
    ← State.reducedRight_congr_comm, ← State.reducedRight_congr_comm]

end Wilde.Core
