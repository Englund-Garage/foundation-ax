import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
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
import QITFoundation.R50.Wilde.Core.CondEntropyChannelBetween
import QITFoundation.R50.Wilde.Core.Coding.ChannelOnLeft
import QITFoundation.R50.Wilde.Core.Coding.CongrChannel

/-!
# Changing the orientation of a channel by swapping factors

Ported from the Apache-2.0 formalization of Wilde's text by the same author.
The channel on the right is the channel on the left conjugated by swaps.
Channel uniqueness extends the product-state calculation to entangled inputs.
The swap identity allows independent universes for the reference and system.
See Wilde §24.5 and Nielsen & Chuang §8.2.
-/

namespace Wilde.Core

open AxQM Wilde.Core.Coding

universe u v

variable {A : QSystem.{v}} {B C : QSystem.{u}}

/-- Swapping a product state interchanges its factors, at independent universes. -/
theorem congr_comm_tmul_univ {X : QSystem.{v}} {Y : QSystem.{u}}
    (ρ : State X) (σ : State Y) :
    (ρ.tmul σ).congr (QSystem.Iso.comm X Y) = σ.tmul ρ := by
  apply State.ext
  rw [State.congr_op, State.tmul_op, State.tmul_op, QSystem.Iso.comm_toIsometry]
  exact TensorProduct.commIsometry_conjStarAlgEquiv_mapL ρ.op σ.op

/-- A channel on the conditioning factor is a channel on the left conjugated by swaps. -/
theorem channelOnConditioner_eq_congr_channelOnLeft
    (g : State B → State C) (hg : IsChannelTo g) (σ : State (A ⊗ B)) :
    channelOnConditioner g hg σ
      = (channelOnLeft g hg (σ.congr (QSystem.Iso.comm A B))).congr
        (QSystem.Iso.comm C A) := by
  have hh : IsChannelTo (fun σ : State (A ⊗ B) =>
      (channelOnLeft g hg (σ.congr (QSystem.Iso.comm A B))).congr
        (QSystem.Iso.comm C A)) :=
    IsChannelTo.comp
      (IsChannelTo.comp (isChannelTo_congr (QSystem.Iso.comm A B))
        (isChannelTo_channelOnLeft g hg))
      (isChannelTo_congr (QSystem.Iso.comm C A))
  have hprod : ∀ (ρ : State A) (τ : State B),
      (channelOnLeft g hg ((ρ.tmul τ).congr (QSystem.Iso.comm A B))).congr
        (QSystem.Iso.comm C A) = ((id : State A → State A) ρ).tmul (g τ) := by
    intro ρ τ
    rw [congr_comm_tmul_univ, channelOnLeft_tmul, congr_comm_tmul_univ]
    rfl
  exact (eq_tensorChannelOf_of_forall_tmul (isChannelTo_of_isChannel isChannel_id) hg hh
    hprod σ).symm

end Wilde.Core
