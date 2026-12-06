import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.ReducedStateComm
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import AxQM.Postulates.API.ReducedStateReshape

/-!
# Reduced states under a reshape of one tensor factor

How the marginals of a bipartite state `ρ` on `S ⊗ T` change when one factor is reshaped by a
system isomorphism (a unitary between two descriptions of that factor) before the partial trace
(Wilde §4.3.3 and §4.6.3; Nielsen & Chuang §2.4.3):

* a reshape of the traced-out factor is invisible to the marginal
  (`State.reducedRight_congr_tmul_refl`, mirroring `State.reducedLeft_congr_tmul_refl`);
* a reshape of the kept factor conjugates the marginal (`State.reducedLeft_congr_tmul_left`,
  `State.reducedRight_congr_tmul_right`).

The `reducedRight` statements are reduced to the `reducedLeft` ones through the factor-swap bridge
`State.reducedRight_congr_comm`, after moving the swap past the reshape.
-/

open scoped InnerProductSpace TensorProduct
noncomputable section
namespace AxQM
variable {S S' T T' : QSystem}

namespace R50Aux

/-- **The factor swap commutes with a product reshape**, up to swapping the reshapes:
`swap ∘ (e ⊗ f) = (f ⊗ e) ∘ swap`, as system isomorphisms `S ⊗ T ≃ₛ T' ⊗ S'`. -/
private theorem iso_tmul_trans_comm (e : S ≃ₛ S') (f : T ≃ₛ T') :
    (QSystem.Iso.tmul e f).trans (QSystem.Iso.comm S' T') =
      (QSystem.Iso.comm S T).trans (QSystem.Iso.tmul f e) := by
  show QSystem.Iso.mk _ = QSystem.Iso.mk _
  congr 1
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  change (QSystem.Iso.comm S' T').toIsometry ((QSystem.Iso.tmul e f).toIsometry (x ⊗ₜ[ℂ] y)) =
    (QSystem.Iso.tmul f e).toIsometry ((QSystem.Iso.comm S T).toIsometry (x ⊗ₜ[ℂ] y))
  rw [QSystem.Iso.tmul_toIsometry_tmul, QSystem.Iso.comm_toIsometry_tmul,
    QSystem.Iso.comm_toIsometry_tmul, QSystem.Iso.tmul_toIsometry_tmul]

end R50Aux

end AxQM
