import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import ToMathlib.Analysis.InnerProductSpace.OperatorSumComposition

open scoped TensorProduct
open ContinuousLinearMap
noncomputable section
namespace ContinuousLinearMap

section
variable {H G K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Nielsen–Chuang Exercise 8.6: if `Φ` has Kraus operators `E i` and `Ψ` has Kraus operators
`F j`, then `Ψ ∘ Φ` has the Kraus operators `F j ∘ E i`, and they still satisfy `∑ K†K ≤ 1`. -/
private theorem isOperatorSum_comp {E : ι → H →L[ℂ] G} {F : κ → G →L[ℂ] K}
    {Φ : (H →L[ℂ] H) →ₗ[ℂ] G →L[ℂ] G} {Ψ : (G →L[ℂ] G) →ₗ[ℂ] K →L[ℂ] K}
    (hE : IsOperatorSum E Φ) (hF : IsOperatorSum F Ψ) :
    IsOperatorSum (fun p : ι × κ => F p.2 ∘L E p.1) (Ψ.comp Φ) := by
  obtain ⟨rfl, hE⟩ := hE
  obtain ⟨rfl, hF⟩ := hF
  refine ⟨?_, ?_⟩
  · -- `krausSumₗ_apply` needs `FiniteDimensional ℂ G`; unfold the (definitional) sum directly.
    ext ρ : 1
    change ∑ j, F j ∘L (∑ i, E i ∘L ρ ∘L adjoint (E i)) ∘L adjoint (F j)
      = ∑ p : ι × κ, (F p.2 ∘L E p.1) ∘L ρ ∘L adjoint (F p.2 ∘L E p.1)
    simp only [adjoint_comp, Fintype.sum_prod_type, comp_finsetSum, finsetSum_comp, comp_assoc]
    exact Finset.sum_comm
  · calc ∑ p : ι × κ, adjoint (F p.2 ∘L E p.1) ∘L (F p.2 ∘L E p.1)
        = ∑ i, adjoint (E i) ∘L (∑ j, adjoint (F j) ∘L F j) ∘L E i := by
          simp only [adjoint_comp, Fintype.sum_prod_type, comp_finsetSum, finsetSum_comp,
            comp_assoc]
      _ ≤ ∑ i, adjoint (E i) ∘L E i := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := (le_def.mp hF).adjoint_conj (E i)
          rw [le_def]
          convert h using 1
          ext x
          simp
      _ ≤ 1 := hE

end

section
variable {H G K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

end
end ContinuousLinearMap
