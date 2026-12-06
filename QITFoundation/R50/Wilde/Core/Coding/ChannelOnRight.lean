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

/-! A channel on the right factor, `id_A ⊗ g`, via its complete Kraus family.
Ported from the Wilde formalization (Apache-2.0); see Nielsen–Chuang §8.2.
-/

namespace Wilde.Core.Coding

open AxQM ContinuousLinearMap
open scoped TensorProduct

noncomputable section
variable {A B C : QSystem}

/-- The Kraus family of `id_A ⊗ g` is `1 ⊗ Kᵢ`. -/
def channelOnRightKraus (g : State B → State C) (hg : IsChannelTo g) :
    krausIdxBetween B C → ((A ⊗ B).space →L[ℂ] (A ⊗ C).space) :=
  fun i => TensorProduct.mapL (1 : A.space →L[ℂ] A.space)
    (Classical.choose (exists_kraus_of_isChannelTo hg) i)

/-- Completeness transports to the Kraus family `1 ⊗ Kᵢ`. -/
theorem channelOnRightKraus_complete (g : State B → State C) (hg : IsChannelTo g) :
    ∑ i, adjoint (channelOnRightKraus (A := A) g hg i) ∘L channelOnRightKraus (A := A) g hg i
      = 1 := by
  have hone : adjoint (1 : A.space →L[ℂ] A.space) ∘L (1 : A.space →L[ℂ] A.space) = 1 := by
    rw [← star_eq_adjoint, star_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hstep : ∀ i, adjoint (channelOnRightKraus (A := A) g hg i)
        ∘L channelOnRightKraus (A := A) g hg i
      = TensorProduct.mapL (1 : A.space →L[ℂ] A.space)
          (adjoint (Classical.choose (exists_kraus_of_isChannelTo hg) i)
            ∘L Classical.choose (exists_kraus_of_isChannelTo hg) i) := by
    intro i
    exact (TensorProduct.mapL_adjoint_comp_self _ _).trans
      (congrArg (fun X => TensorProduct.mapL X _) hone)
  trans ∑ i, TensorProduct.mapL (1 : A.space →L[ℂ] A.space)
    (adjoint (Classical.choose (exists_kraus_of_isChannelTo hg) i)
      ∘L Classical.choose (exists_kraus_of_isChannelTo hg) i)
  · exact Finset.sum_congr rfl fun i _ => hstep i
  · refine (TensorProduct.mapL_sum_right (1 : A.space →L[ℂ] A.space)
      (fun i => adjoint (Classical.choose (exists_kraus_of_isChannelTo hg) i)
        ∘L Classical.choose (exists_kraus_of_isChannelTo hg) i)).symm.trans ?_
    rw [(Classical.choose_spec (exists_kraus_of_isChannelTo hg)).1]
    exact TensorProduct.mapL_one

/-- The channel `id_A ⊗ g` on bipartite states. -/
def channelOnRight (g : State B → State C) (hg : IsChannelTo g) :
    State (A ⊗ B) → State (A ⊗ C) :=
  krausStateBetween (channelOnRightKraus g hg) (channelOnRightKraus_complete g hg)

/-- The right-factor construction is a channel between the composite systems. -/
theorem isChannelTo_channelOnRight (g : State B → State C) (hg : IsChannelTo g) :
    IsChannelTo (channelOnRight (A := A) g hg) :=
  isChannelTo_of_kraus _ (channelOnRightKraus_complete g hg) (fun _ => rfl)

/-- On product states, the construction leaves the left factor unchanged. -/
theorem channelOnRight_tmul (g : State B → State C) (hg : IsChannelTo g)
    (ρ : State A) (σ : State B) :
    channelOnRight g hg (ρ.tmul σ) = ρ.tmul (g σ) := by
  classical
  apply State.ext
  set K := Classical.choose (exists_kraus_of_isChannelTo hg) with hK
  have hspec : (g σ).op = krausSumₗ K σ.op :=
    (Classical.choose_spec (exists_kraus_of_isChannelTo hg)).2 σ
  have h1 : adjoint (1 : A.space →L[ℂ] A.space) = 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.adjoint_id
  have hid : (1 : A.space →L[ℂ] A.space) ∘L ρ.op ∘L
      adjoint (1 : A.space →L[ℂ] A.space) = ρ.op := by
    rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  have hterm : ∀ i, channelOnRightKraus (A := A) g hg i ∘L (ρ.tmul σ).op
        ∘L adjoint (channelOnRightKraus (A := A) g hg i)
      = TensorProduct.mapL ρ.op (K i ∘L σ.op ∘L adjoint (K i)) := by
    intro i
    exact (TensorProduct.mapL_comp_self (1 : A.space →L[ℂ] A.space)
      (K i) ρ.op σ.op).trans (congrArg (fun X => TensorProduct.mapL X _) hid)
  refine (ContinuousLinearMap.krausSumₗ_apply _ _).trans ?_
  refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
  refine (TensorProduct.mapL_sum_right _ _).symm.trans ?_
  rw [State.tmul_op, hspec, ContinuousLinearMap.krausSumₗ_apply]

end
end Wilde.Core.Coding
