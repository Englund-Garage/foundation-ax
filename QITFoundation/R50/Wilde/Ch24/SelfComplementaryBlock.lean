import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.API.ReducedStateReshape
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.Wilde.Core.Coding.ChannelTransport

/-!
# Transport identities for self-complementary channels

Ported from the Wilde formalization (Apache-2.0). These two transport identities support
Wilde, Quantum Information Theory (2nd ed.), §24.2. Marginal transport uses
unitary invariance of the partial trace (Nielsen & Chuang, §2.4.3).
-/

namespace Wilde.Ch24

open AxQM Wilde.Core.Coding

/-- The left marginal of a state transported along `e ⊗ f` is its left
marginal transported along `e`. -/
theorem State.reducedLeft_congr_tmul {S S' T T' : QSystem} (e : S ≃ₛ S') (f : T ≃ₛ T')
    (ρ : State (S ⊗ T)) :
    (ρ.congr (QSystem.Iso.tmul e f)).reducedLeft = ρ.reducedLeft.congr e := by
  rw [State.congr_tmul_eq_congr_congr, State.reducedLeft_congr_tmul_refl,
    State.reducedLeft_congr_tmul_left]

/-- Transporting a state map there and back is the identity. -/
theorem transportMap_symm_transportMap {S T : QSystem} (e : S ≃ₛ T) (N : State S → State S) :
    transportMap e.symm (transportMap e N) = N := by
  funext ρ
  simp only [transportMap_apply, QSystem.Iso.symm_symm, State.congr_symm_congr]

end Wilde.Ch24
