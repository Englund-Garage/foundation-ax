import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSumComposition
import ToMathlib.Analysis.InnerProductSpace.OperatorSumTheorem
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSumReverse
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator

namespace Wilde.Core

open AxQM ContinuousLinearMap

universe u v w

variable {S : QSystem.{u}} {T : QSystem.{v}}

/-- A channel between systems is the restriction to states of a completely positive,
trace-preserving superoperator (Nielsen–Chuang §8.2). -/
def IsChannelTo (f : State S → State T) : Prop :=
  ∃ Φ : (S.space →L[ℂ] S.space) →ₗ[ℂ] (T.space →L[ℂ] T.space),
    ContinuousLinearMap.IsCompletelyPositive Φ ∧
    (∀ A : S.space →L[ℂ] S.space,
      LinearMap.trace ℂ T.space ↑(Φ A) = LinearMap.trace ℂ S.space ↑A) ∧
    ∀ ρ : State S, (f ρ).op = Φ ρ.op

/-- On endomorphisms the heterogeneous and homogeneous channel predicates coincide. -/
theorem isChannelTo_of_isChannel {f : State S → State S} (h : IsChannel f) :
    IsChannelTo f := h

/-- The heterogeneous channel predicate specializes to the homogeneous one. -/
theorem isChannel_of_isChannelTo {f : State S → State S} (h : IsChannelTo f) :
    IsChannel f := h

/-- Channels compose, using their Kraus representations (Nielsen–Chuang Theorem 8.1
and Exercise 8.6). -/
theorem IsChannelTo.comp {U : QSystem.{w}} {f : State S → State T} {g : State T → State U}
    (hf : IsChannelTo f) (hg : IsChannelTo g) : IsChannelTo (fun ρ => g (f ρ)) := by
  obtain ⟨Φ, hΦcp, hΦtp, hΦ⟩ := hf
  obtain ⟨Ψ, hΨcp, hΨtp, hΨ⟩ := hg
  obtain ⟨_, _, E, hE⟩ :=
    (ContinuousLinearMap.satisfiesOperationAxioms_iff_isOperatorSum Φ).mp
      ⟨hΦcp, fun ρ _ => le_of_eq (by rw [hΦtp ρ])⟩
  obtain ⟨_, _, F, hF⟩ :=
    (ContinuousLinearMap.satisfiesOperationAxioms_iff_isOperatorSum Ψ).mp
      ⟨hΨcp, fun ρ _ => le_of_eq (by rw [hΨtp ρ])⟩
  refine ⟨Ψ ∘ₗ Φ, (hE.comp_satisfiesAxioms hF).1, ?_, ?_⟩
  · intro A
    rw [LinearMap.comp_apply, hΨtp (Φ A), hΦtp A]
  · intro ρ
    rw [hΨ, hΦ, LinearMap.comp_apply]

end Wilde.Core
