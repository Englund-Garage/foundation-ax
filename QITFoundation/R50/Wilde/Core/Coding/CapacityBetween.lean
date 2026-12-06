import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSumReverse
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo

/-! Cross-system Kraus presentations, ported from the Wilde formalization (Apache-2.0).
The operator-sum and trace identities apply to distinct input and output spaces.
-/

namespace Wilde.Core.Coding

open AxQM ContinuousLinearMap
open scoped TensorProduct

universe u
noncomputable section
variable {S T : QSystem.{u}}

/-- The Choi index for a channel between two systems. -/
abbrev krausIdxBetween (S T : QSystem) : Type :=
  Fin (Module.finrank ℂ (TensorProduct ℂ S.space T.space))

/-- A cross-system channel admits a complete Kraus presentation (N&C Theorem 8.1). -/
theorem exists_kraus_of_isChannelTo {E : State S → State T}
    (h : IsChannelTo E) :
    ∃ A : krausIdxBetween S T → S.space →L[ℂ] T.space,
      (∑ i, adjoint (A i) ∘L A i = 1) ∧ ∀ ρ : State S, (E ρ).op = krausSumₗ A ρ.op := by
  obtain ⟨Φ, hCP, hTP, hEq⟩ := h
  have hTNI : ContinuousLinearMap.IsTraceNonIncreasing Φ := by
    intro ρ _
    rw [hTP ρ]
  obtain ⟨A, hA1, _⟩ := ContinuousLinearMap.SatisfiesOperationAxioms.isOperatorSum ⟨hCP, hTNI⟩
  refine ⟨A, ?_, ?_⟩
  · exact ContinuousLinearMap.sum_adjoint_comp_eq_one_of_trace_krausSumₗ_eq A
      (fun ρ => by rw [← hA1]; exact hTP ρ)
  · intro ρ
    rw [hEq ρ, hA1]

/-- A complete cross-system Kraus family preserves density operators. -/
theorem isDensityOp_krausSum_between {ι : Type*} [Fintype ι]
    (A : ι → S.space →L[ℂ] T.space) (hA : ∑ i, adjoint (A i) ∘L A i = 1)
    {ρ : S.space →L[ℂ] S.space} (hρ : ρ.IsDensityOp) : (krausSumₗ A ρ).IsDensityOp := by
  rw [isDensityOp_iff]
  refine ⟨krausSumₗ_isPositive A hρ.isPositive, ?_⟩
  rw [trace_krausSumₗ, hA, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  exact hρ.trace_eq_one

/-- The state map `ρ ↦ Σₐ Aₐ ρ Aₐ†` of a complete cross-system Kraus family. -/
def krausStateBetween {κ : Type*} [Fintype κ] (A : κ → S.space →L[ℂ] T.space)
    (hA : ∑ a, adjoint (A a) ∘L A a = 1) (ρ : State S) : State T where
  op := krausSumₗ A ρ.op
  isDensity := isDensityOp_krausSum_between A hA ρ.isDensity

/-- A complete cross-system Kraus presentation defines a channel (N&C Theorem 8.1). -/
theorem isChannelTo_of_kraus {ι : Type*} [Fintype ι] (A : ι → S.space →L[ℂ] T.space)
    (hA : ∑ i, adjoint (A i) ∘L A i = 1) {f : State S → State T}
    (hf : ∀ ρ : State S, (f ρ).op = krausSumₗ A ρ.op) : IsChannelTo f := by
  refine ⟨krausSumₗ A, ?_, ?_, hf⟩
  · exact (ContinuousLinearMap.IsOperatorSum.satisfiesAxioms
      (E := A) (Φ := krausSumₗ A) ⟨rfl, le_of_eq hA⟩).1
  · intro X
    rw [trace_krausSumₗ, hA, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

end
end Wilde.Core.Coding
