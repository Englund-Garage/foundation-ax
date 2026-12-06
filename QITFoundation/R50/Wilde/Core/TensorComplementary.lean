import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.CompositeState
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.StateSpace
import AxQM.Postulates.API.CompositeStateEvolution
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.Interchange
import ToMathlib.Analysis.InnerProductSpace.TensorProductInterchange
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.InterchangeMarginal
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.API.QuantumChannel
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.Complementary
import QITFoundation.R50.Wilde.Core.DilationSuper
import QITFoundation.R50.Wilde.Core.InterchangeMarginalRight
import QITFoundation.R50.Wilde.Core.TensorChannelExt
import QITFoundation.R50.Wilde.Core.TensorChannelRegroup

/-!
# Complementary channels of tensor products

Ported from the Apache-2.0 formalization of Wilde's text by the same author. Two unitary dilations
are tensored and regrouped into system and environment factors. Linearity on
operators extends the product-state identities to all states (Wilde §13.5;
Nielsen and Chuang §8.2.3).
-/

namespace Wilde.Core

open AxQM
open scoped TensorProduct

universe u
variable {A B EA EB : QSystem.{u}}

/-- Run two dilations side by side, then regroup systems and environments. -/
noncomputable def jointDilation (UN : Evolution (A ⊗ EA)) (UM : Evolution (B ⊗ EB)) :
    Evolution ((A ⊗ B) ⊗ (EA ⊗ EB)) :=
  Evolution.congr (QSystem.Iso.interchange A EA B EB) (UN.tmul UM)

/-- The joint evolution splits on product dilation inputs. -/
theorem jointDilation_evolve_tmul (UN : Evolution (A ⊗ EA)) (UM : Evolution (B ⊗ EB))
    (ωN : PureState EA) (ωM : PureState EB) (ρ : State A) (σ : State B) :
    (jointDilation UN UM).evolve ((ρ.tmul σ).tmul (ωN.tmul ωM).toState)
      = State.congr (QSystem.Iso.interchange A EA B EB)
          ((UN.evolve (ρ.tmul ωN.toState)).tmul (UM.evolve (σ.tmul ωM.toState))) := by
  unfold jointDilation
  rw [PureState.toState_tmul,
    ← Wilde.Core.State.congr_interchange_tmul_tmul ρ ωN.toState σ ωM.toState,
    Evolution.congr_evolve_congr, Evolution.tmul_evolve]

/-- The system marginal is the product of the two dilated channels. -/
theorem jointDilation_dilatedChannel_tmul (UN : Evolution (A ⊗ EA)) (UM : Evolution (B ⊗ EB))
    (ωN : PureState EA) (ωM : PureState EB) (ρ : State A) (σ : State B) :
    (ρ.tmul σ).dilatedChannel (jointDilation UN UM) (ωN.tmul ωM)
      = (ρ.dilatedChannel UN ωN).tmul (σ.dilatedChannel UM ωM) := by
  unfold State.dilatedChannel
  rw [jointDilation_evolve_tmul, State.reducedLeft_congr_interchange_tmul]

/-- The environment marginal is the product of the two environment marginals. -/
theorem jointDilation_reducedRight_tmul (UN : Evolution (A ⊗ EA)) (UM : Evolution (B ⊗ EB))
    (ωN : PureState EA) (ωM : PureState EB) (ρ : State A) (σ : State B) :
    ((jointDilation UN UM).evolve ((ρ.tmul σ).tmul (ωN.tmul ωM).toState)).reducedRight
      = ((UN.evolve (ρ.tmul ωN.toState)).reducedRight).tmul
          ((UM.evolve (σ.tmul ωM.toState)).reducedRight) := by
  rw [jointDilation_evolve_tmul, Wilde.Core.State.reducedRight_congr_interchange_tmul]

/-- The environment channel of the joint dilation. -/
noncomputable def tensorComplement (UN : Evolution (A ⊗ EA)) (UM : Evolution (B ⊗ EB))
    (ωN : PureState EA) (ωM : PureState EB) : State (A ⊗ B) → State (EA ⊗ EB) :=
  fun τ => ((jointDilation UN UM).evolve (τ.tmul (ωN.tmul ωM).toState)).reducedRight

/-- The tensor complement acts factorwise on product states. -/
theorem tensorComplement_tmul (UN : Evolution (A ⊗ EA)) (UM : Evolution (B ⊗ EB))
    (ωN : PureState EA) (ωM : PureState EB) (ρ : State A) (σ : State B) :
    tensorComplement UN UM ωN ωM (ρ.tmul σ)
      = ((UN.evolve (ρ.tmul ωN.toState)).reducedRight).tmul
          ((UM.evolve (σ.tmul ωM.toState)).reducedRight) :=
  jointDilation_reducedRight_tmul UN UM ωN ωM ρ σ

/-- Product agreement identifies the presented channel with the joint dilation on every state. -/
theorem dilatedChannel_jointDilation_eq {N : State A → State A} {M : State B → State B}
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNMch : IsChannel NM)
    (hNMprod : ∀ (ρ : State A) (σ : State B), NM (ρ.tmul σ) = (N ρ).tmul (M σ))
    (UN : Evolution (A ⊗ EA)) (ωN : PureState EA)
    (hUN : ∀ ρ : State A, ρ.dilatedChannel UN ωN = N ρ)
    (UM : Evolution (B ⊗ EB)) (ωM : PureState EB)
    (hUM : ∀ σ : State B, σ.dilatedChannel UM ωM = M σ)
    (τ : State (A ⊗ B)) :
    τ.dilatedChannel (jointDilation UN UM) (ωN.tmul ωM) = NM τ := by
  obtain ⟨Φ, -, -, hΦ⟩ := hNMch
  have hEq : dilationSuperOf (A ⊗ B) (EA ⊗ EB) (jointDilation UN UM) (ωN.tmul ωM) = Φ := by
    refine superoperator_ext_of_forall_tmul (fun ρ σ => ?_)
    have h1 : dilationSuperOf (A ⊗ B) (EA ⊗ EB) (jointDilation UN UM) (ωN.tmul ωM)
          (TensorProduct.mapL ρ.op σ.op)
        = ((ρ.tmul σ).dilatedChannel (jointDilation UN UM) (ωN.tmul ωM)).op := by
      rw [← State.tmul_op, ← op_dilatedChannel]
    have h2 : Φ (TensorProduct.mapL ρ.op σ.op) = (NM (ρ.tmul σ)).op := by
      rw [← State.tmul_op, ← hΦ]
    rw [h1, h2, jointDilation_dilatedChannel_tmul, hUN, hUM, hNMprod]
  apply State.ext
  rw [op_dilatedChannel, hEq, ← hΦ]

/-- The constructed environment channel is complementary to the presented tensor channel. -/
theorem isComplementary_tensorComplement {N : State A → State A} {M : State B → State B}
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNMch : IsChannel NM)
    (hNMprod : ∀ (ρ : State A) (σ : State B), NM (ρ.tmul σ) = (N ρ).tmul (M σ))
    (UN : Evolution (A ⊗ EA)) (ωN : PureState EA)
    (hUN : ∀ ρ : State A, ρ.dilatedChannel UN ωN = N ρ)
    (UM : Evolution (B ⊗ EB)) (ωM : PureState EB)
    (hUM : ∀ σ : State B, σ.dilatedChannel UM ωM = M σ) :
    IsComplementary NM (tensorComplement UN UM ωN ωM) :=
  ⟨jointDilation UN UM, ωN.tmul ωM,
    fun τ => dilatedChannel_jointDilation_eq hNMch hNMprod UN ωN hUN UM ωM hUM τ,
    fun _ => rfl⟩

/-- A degrading equation checked on products holds on arbitrary inputs. -/
theorem tensorComplement_eq_of_forall_tmul
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNMch : IsChannel NM)
    {D : State (A ⊗ B) → State (EA ⊗ EB)} (hD : IsChannelTo D)
    (UN : Evolution (A ⊗ EA)) (ωN : PureState EA) (UM : Evolution (B ⊗ EB)) (ωM : PureState EB)
    (hprod : ∀ (ρ : State A) (σ : State B),
      tensorComplement UN UM ωN ωM (ρ.tmul σ) = D (NM (ρ.tmul σ)))
    (τ : State (A ⊗ B)) :
    tensorComplement UN UM ωN ωM τ = D (NM τ) := by
  obtain ⟨Ψ, -, -, hΨ⟩ := IsChannelTo.comp (isChannelTo_of_isChannel hNMch) hD
  have hEq : dilationEnvSuperOf (A ⊗ B) (EA ⊗ EB) (jointDilation UN UM) (ωN.tmul ωM) = Ψ := by
    refine superoperator_ext_of_forall_tmul' (fun ρ σ => ?_)
    have h1 : dilationEnvSuperOf (A ⊗ B) (EA ⊗ EB) (jointDilation UN UM) (ωN.tmul ωM)
          (TensorProduct.mapL ρ.op σ.op)
        = (tensorComplement UN UM ωN ωM (ρ.tmul σ)).op := by
      rw [← State.tmul_op, ← op_dilationEnv]
      rfl
    have h2 : Ψ (TensorProduct.mapL ρ.op σ.op) = (D (NM (ρ.tmul σ))).op := by
      rw [← State.tmul_op, ← hΨ]
    rw [h1, h2, hprod]
  apply State.ext
  have hleft : (tensorComplement UN UM ωN ωM τ).op
      = dilationEnvSuperOf (A ⊗ B) (EA ⊗ EB) (jointDilation UN UM) (ωN.tmul ωM) τ.op :=
    op_dilationEnv τ (jointDilation UN UM) (ωN.tmul ωM)
  rw [hleft, hEq, ← hΨ]

end Wilde.Core
