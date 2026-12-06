import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSumReverse
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.Wilde.Core.ChannelAmpliation
import QITFoundation.R50.Wilde.Core.IsometricExtension

/-! Reference extension of channels, ported from the supplied Apache-2.0
Wilde.Core.TensorChannelRef source. -/
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap TensorProduct
noncomputable section
namespace Wilde.Core
open AxQM
variable {R B : QSystem} {ι : Type*} [Fintype ι]

/-- Tensor each Kraus operator with the identity on the reference. -/
def refExtKraus (R : QSystem) (E : ι → B.space →L[ℂ] B.space) :
    ι → (R ⊗ B).space →L[ℂ] (R ⊗ B).space :=
  fun k => TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E k)

/-- Reference extension preserves Kraus completeness. -/
theorem sum_adjoint_refExtKraus_comp (R : QSystem) (E : ι → B.space →L[ℂ] B.space)
    (hE : ∑ k, adjoint (E k) ∘L E k = 1) :
    ∑ k, adjoint (refExtKraus R E k) ∘L refExtKraus R E k = 1 := by
  unfold refExtKraus
  unfold QSystem.compose at *
  have hone : adjoint (1 : R.space →L[ℂ] R.space) ∘L (1 : R.space →L[ℂ] R.space) = 1 := by
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  have step : ∀ k, adjoint (TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E k)) ∘L TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E k)
      = TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (adjoint (E k) ∘L E k) := by
    intro k
    have h := TensorProduct.mapL_adjoint_comp_self (1 : R.space →L[ℂ] R.space) (E k)
    rw [hone] at h
    exact h
  calc ∑ k, adjoint (TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E k)) ∘L TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (E k)
      = ∑ k, TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (adjoint (E k) ∘L E k) :=
        Finset.sum_congr rfl fun k _ => step k
    _ = TensorProduct.mapL (1 : R.space →L[ℂ] R.space) (∑ k, adjoint (E k) ∘L E k) :=
        (TensorProduct.mapL_one_sum_right _).symm
    _ = 1 := by rw [hE, TensorProduct.mapL_one]

universe u

/-- The reference ampliation of a channel is a channel on states. -/
theorem isChannel_ampliationState {A : QSystem.{u}}
    (N : (A.space →L[ℂ] A.space) →ₗ[ℂ] (A.space →L[ℂ] A.space)) (hN : IsChannelBetween N)
    (R : QSystem.{u}) : IsChannel (ampliationState N hN R) := by
  have hTNI : ContinuousLinearMap.IsTraceNonIncreasing N := by intro ρ _; rw [hN.2 ρ]
  obtain ⟨E, hE, _⟩ := ContinuousLinearMap.SatisfiesOperationAxioms.isOperatorSum ⟨hN.1, hTNI⟩
  have hTP : ∑ z, adjoint (E z) ∘L E z = 1 :=
    sum_adjoint_comp_eq_one_of_trace_krausSumₗ_eq E (fun X => by have := hN.2 X; rwa [hE] at this)
  refine isChannel_of_kraus (refExtKraus R E) (sum_adjoint_refExtKraus_comp R E hTP) ?_
  intro ρ
  apply ContinuousLinearMap.coe_injective
  rw [ampliationState_op, hE, superopAmpliationₗ_krausSumₗ_coe]
  rfl

/-- On product states, only the second factor changes. -/
theorem ampliationState_tmul {A : QSystem.{u}}
    (N : (A.space →L[ℂ] A.space) →ₗ[ℂ] (A.space →L[ℂ] A.space)) (hN : IsChannelBetween N)
    (R : QSystem.{u}) {M : State A → State A} (hM : ∀ σ : State A, (M σ).op = N σ.op)
    (ρ : State R) (σ : State A) :
    ampliationState N hN R (ρ.tmul σ) = ρ.tmul (M σ) := by
  unfold QSystem.compose at *
  have hTNI : ContinuousLinearMap.IsTraceNonIncreasing N := by intro τ _; rw [hN.2 τ]
  obtain ⟨E, hE, _⟩ := ContinuousLinearMap.SatisfiesOperationAxioms.isOperatorSum ⟨hN.1, hTNI⟩
  apply State.ext
  apply ContinuousLinearMap.coe_injective
  rw [ampliationState_op, hE, superopAmpliationₗ_krausSumₗ_coe]
  have hrhs : (ρ.tmul (M σ)).op = TensorProduct.mapL ρ.op (krausSumₗ E σ.op) := by
    rw [State.tmul_op, hM σ, hE]
  rw [hrhs]
  have href : (1 : R.space →L[ℂ] R.space) ∘L ρ.op ∘L adjoint (1 : R.space →L[ℂ] R.space) = ρ.op := by
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  have hcalc : krausSumₗ (refExtKraus R E) (TensorProduct.mapL ρ.op σ.op)
      = TensorProduct.mapL ρ.op (krausSumₗ E σ.op) := by
    unfold refExtKraus
    unfold QSystem.compose
    rw [krausSumₗ_apply, krausSumₗ_apply, TensorProduct.mapL_sum_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := TensorProduct.mapL_comp_self (1 : R.space →L[ℂ] R.space) (E k) ρ.op σ.op
    rw [href] at h
    exact h
  exact congrArg _ hcalc

/-- Every state channel admits an identity reference extension. -/
theorem exists_ampliation_of_isChannel {A : QSystem.{u}} (R : QSystem.{u})
    {M : State A → State A} (hM : IsChannel M) :
    ∃ NRA : State (R ⊗ A) → State (R ⊗ A),
      IsChannel NRA ∧ ∀ (ρ : State R) (σ : State A), NRA (ρ.tmul σ) = ρ.tmul (M σ) := by
  obtain ⟨Φ, hCP, hTP, hEq⟩ := hM
  have hN : IsChannelBetween Φ := ⟨hCP, hTP⟩
  exact ⟨ampliationState Φ hN R, isChannel_ampliationState Φ hN R,
    fun ρ σ => ampliationState_tmul Φ hN R hEq ρ σ⟩
end Wilde.Core
