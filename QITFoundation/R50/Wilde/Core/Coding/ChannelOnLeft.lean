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
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo

/-! A channel acting on one factor of a bipartite state, `f ⊗ id_B`, ported from the Wilde formalization
(Apache-2.0).

Entanglement-assisted coding (Wilde §21.1–21.2) sends Alice's half of a shared, typically
entangled, state through a channel while Bob's half is untouched; that needs a map
`State (A ⊗ B) → State (C ⊗ B)` built from a channel `State A → State C`.

A channel has a Kraus presentation `{K_i}` (`exists_kraus_of_isChannelTo`, N&C Theorem 8.1), and
`f ⊗ id` has Kraus family `{K_i ⊗ 1}`. Completeness transports:
`∑ (K_i ⊗ 1)† (K_i ⊗ 1) = (∑ K_i† K_i) ⊗ 1 = 1 ⊗ 1 = 1`. The Kraus family is chosen
(`Classical.choose`), but the value on product states is pinned by `channelOnLeft_tmul`,
`(f ⊗ id)(ρ ⊗ σ) = f(ρ) ⊗ σ`.
-/

namespace Wilde.Core.Coding

open AxQM ContinuousLinearMap
open scoped TensorProduct

noncomputable section

variable {A C B : QSystem}

/-- The Kraus family of `f ⊗ id_B`: each operation element of `f`, tensored with the identity. -/
def channelOnLeftKraus (f : State A → State C) (hf : IsChannelTo f) :
    krausIdxBetween A C → ((A ⊗ B).space →L[ℂ] (C ⊗ B).space) :=
  fun i => TensorProduct.mapL (Classical.choose (exists_kraus_of_isChannelTo hf) i)
    (1 : B.space →L[ℂ] B.space)

/-- **Completeness transports to the tensored family**: `∑ (K_i ⊗ 1)† (K_i ⊗ 1) = 1`. -/
theorem channelOnLeftKraus_complete (f : State A → State C) (hf : IsChannelTo f) :
    ∑ i, adjoint (channelOnLeftKraus (B := B) f hf i) ∘L channelOnLeftKraus (B := B) f hf i
      = 1 := by
  set K := Classical.choose (exists_kraus_of_isChannelTo hf) with hK
  have hone : adjoint (1 : B.space →L[ℂ] B.space) ∘L (1 : B.space →L[ℂ] B.space) = 1 := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_comp]
  have hstep : ∀ i, adjoint (channelOnLeftKraus (B := B) f hf i)
        ∘L channelOnLeftKraus (B := B) f hf i
      = TensorProduct.mapL (adjoint (K i) ∘L K i) (1 : B.space →L[ℂ] B.space) := by
    intro i
    exact (TensorProduct.mapL_adjoint_comp_self _ _).trans (congrArg _ hone)
  refine (Finset.sum_congr rfl fun i _ => hstep i).trans ?_
  refine (TensorProduct.mapL_sum_left _ _).symm.trans ?_
  rw [(Classical.choose_spec (exists_kraus_of_isChannelTo hf)).1]
  exact TensorProduct.mapL_one

/-- **A channel acting on the left factor**, `f ⊗ id_B : State (A ⊗ B) → State (C ⊗ B)`. -/
def channelOnLeft (f : State A → State C) (hf : IsChannelTo f) :
    State (A ⊗ B) → State (C ⊗ B) :=
  krausStateBetween (channelOnLeftKraus f hf) (channelOnLeftKraus_complete f hf)

/-- `f ⊗ id_B` is itself a channel, so the output of an entanglement-assisted code is a state
and the construction composes. -/
theorem isChannelTo_channelOnLeft (f : State A → State C) (hf : IsChannelTo f) :
    IsChannelTo (channelOnLeft (B := B) f hf) :=
  isChannelTo_of_kraus _ (channelOnLeftKraus_complete f hf) (fun _ => rfl)

/-- **What pins the construction: `(f ⊗ id)(ρ ⊗ σ) = f(ρ) ⊗ σ`.** `channelOnLeft` chooses a
Kraus family; this says its value acts as `f` on the left factor and leaves the right alone. -/
theorem channelOnLeft_tmul (f : State A → State C) (hf : IsChannelTo f)
    (ρ : State A) (σ : State B) :
    channelOnLeft f hf (ρ.tmul σ) = (f ρ).tmul σ := by
  classical
  apply State.ext
  set K := Classical.choose (exists_kraus_of_isChannelTo hf) with hK
  have hspec : (f ρ).op = krausSumₗ K ρ.op :=
    (Classical.choose_spec (exists_kraus_of_isChannelTo hf)).2 ρ
  have h1 : adjoint (1 : B.space →L[ℂ] B.space) = 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.adjoint_id
  have hid : (1 : B.space →L[ℂ] B.space) ∘L (σ.op ∘L (1 : B.space →L[ℂ] B.space)) = σ.op := by
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  have hterm : ∀ i, channelOnLeftKraus (B := B) f hf i ∘L (ρ.tmul σ).op
        ∘L adjoint (channelOnLeftKraus (B := B) f hf i)
      = TensorProduct.mapL (K i ∘L ρ.op ∘L adjoint (K i)) σ.op := by
    intro i
    have hadj : adjoint (channelOnLeftKraus (B := B) f hf i)
        = TensorProduct.mapL (adjoint (K i)) (1 : B.space →L[ℂ] B.space) :=
      (TensorProduct.mapL_adjoint _ _).trans (congrArg _ h1)
    rw [hadj, State.tmul_op]
    show TensorProduct.mapL (K i) (1 : B.space →L[ℂ] B.space)
        ∘L (TensorProduct.mapL ρ.op σ.op
          ∘L TensorProduct.mapL (adjoint (K i)) (1 : B.space →L[ℂ] B.space)) = _
    -- Upstream `mapL_comp` reads `mapL (f₁ ∘L f₂) (g₁ ∘L g₂) = mapL f₁ g₁ ∘L mapL f₂ g₂`
    -- (the reverse of the fork's orientation), hence `.symm`, with explicit arguments.
    refine (congrArg (TensorProduct.mapL (K i) (1 : B.space →L[ℂ] B.space) ∘L ·)
      (TensorProduct.mapL_comp ρ.op (adjoint (K i)) σ.op
        (1 : B.space →L[ℂ] B.space)).symm).trans ?_
    refine (TensorProduct.mapL_comp (K i) (ρ.op ∘L adjoint (K i))
      (1 : B.space →L[ℂ] B.space) (σ.op ∘L (1 : B.space →L[ℂ] B.space))).symm.trans ?_
    exact congrArg _ hid
  refine (ContinuousLinearMap.krausSumₗ_apply _ _).trans ?_
  refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
  refine (TensorProduct.mapL_sum_left _ _).symm.trans ?_
  rw [State.tmul_op, hspec, ContinuousLinearMap.krausSumₗ_apply]

end

end Wilde.Core.Coding
