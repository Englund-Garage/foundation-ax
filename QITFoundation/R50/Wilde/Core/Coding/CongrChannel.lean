import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo

/-!
# Relabelling a quantum system is a channel

Ported from the Wilde formalization (Apache-2.0). A system isomorphism acts by unitary
conjugation, with its isometry as a single Kraus operator. This supplies the
channel property for re-bracketing in Wilde §25.1; see also N&C §8.2.
-/

namespace Wilde.Core.Coding

open AxQM ContinuousLinearMap

universe u

noncomputable section

variable {S T : QSystem.{u}}

/-- The one-element Kraus family of a relabelling. -/
def congrKraus (e : S ≃ₛ T) : Fin 1 → (S.space →L[ℂ] T.space) :=
  fun _ => (e.toIsometry : S.space →L[ℂ] T.space)

/-- Completeness is the isometry identity `e† e = 1`. -/
theorem congrKraus_complete (e : S ≃ₛ T) :
    ∑ i, adjoint (congrKraus e i) ∘L congrKraus e i = 1 := by
  simp only [congrKraus, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  ext x
  simp

/-- Transporting a state along a system isomorphism is a channel. -/
theorem isChannelTo_congr (e : S ≃ₛ T) : IsChannelTo (fun ρ : State S => ρ.congr e) :=
  isChannelTo_of_kraus (congrKraus e) (congrKraus_complete e) (fun ρ => by
    rw [State.congr_op, LinearIsometryEquiv.conjStarAlgEquiv_apply,
      ContinuousLinearMap.krausSumₗ_apply]
    simp only [congrKraus, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    rw [LinearIsometryEquiv.adjoint_eq_symm])

end

end Wilde.Core.Coding
