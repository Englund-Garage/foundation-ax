import QITFoundation.API.Entropy
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Core.ConditionalEntropy
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.QuantumChannel
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import QITFoundation.R50.QA.Postulates.API.ReducedStateReshape
import QITFoundation.R50.QA.Postulates.API.ReducedStateTransport
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.Postulates.API.TensorPowSplit
import QITFoundation.R50.Wilde.Core.Coding.TensorPower
import QITFoundation.R50.Wilde.Core.Coding.TensorPowerSplit

/-! # Transport of a state map along a system isomorphism, and the block tower at level one

Ported from the Wilde formalization `Wilde/Core/Coding/ChannelTransport.lean` (Apache-2.0); Wilde, *Quantum
Information Theory*, §4.6.3 (isometric and unitary channels), Definition 11.5.1 and Property 11.1.5
(coherent information, isometric invariance of the entropy), Part V (memoryless `n`-use channels).

* Stage A: the coherent information `I(A⟩B)` of a bipartite state is invariant under a product
  isomorphism `e ⊗ f` (`coherentInfoOfState_congr_tmul`), via the factorisation of `e ⊗ f` into
  its left and right halves (`State.congr_tmul_eq_congr_congr`) and the transport of the right
  marginal (`State.reducedRight_congr_tmul`).
* Stage B: `transportMap e N = ρ ↦ e (N (e⁻¹ ρ))` and its channel property.
* Stage E: the block tower `E^{⊗1}` is `E` transported along the one-factor collapse
  `QSystem.tensorPowOne` (`blockChannel_one`).

Only the declarations the R50 packet lists are ported; the mutual-information and Holevo stages of
the original file are not needed by it.

Adaptation to ax-foundations: `isChannel_transportMap` and `blockChannel_one` are read off the
already-ported `isChannel_congrTransport` and `blockChannel_tensorPowOne_congr`
(`Wilde/Core/Coding/TensorPowerSplit.lean`), since `transportMap e N` unfolds to the lambda those
lemmas are stated on.
-/

namespace Wilde.Core.Coding

open AxQM
open scoped TensorProduct

/-! ## Stage A — transport of the coherent information along a product isomorphism `e ⊗ f` -/

/-- `Iso.tmul e f` factors as the left transport followed by the right transport. Stated on `State`
because that is where it is used; the isometries agree on pure tensors (`Iso.tmul_toIsometry_tmul`). -/
theorem State.congr_tmul_eq_congr_congr {S S' T T' : QSystem} (e : S ≃ₛ S') (f : T ≃ₛ T')
    (ρ : State (S ⊗ T)) :
    ρ.congr (QSystem.Iso.tmul e f)
      = (ρ.congr (QSystem.Iso.tmul e (QSystem.Iso.refl T))).congr
          (QSystem.Iso.tmul (QSystem.Iso.refl S') f) := by
  rw [← State.congr_trans]
  congr 1
  -- the two isometries agree on every pure tensor, hence everywhere.
  show QSystem.Iso.mk _ = QSystem.Iso.mk _
  congr 1
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  show (QSystem.Iso.tmul e f).toIsometry (x ⊗ₜ[ℂ] y)
    = (QSystem.Iso.tmul (QSystem.Iso.refl S') f).toIsometry
        ((QSystem.Iso.tmul e (QSystem.Iso.refl T)).toIsometry (x ⊗ₜ[ℂ] y))
  rw [QSystem.Iso.tmul_toIsometry_tmul, QSystem.Iso.tmul_toIsometry_tmul,
    QSystem.Iso.tmul_toIsometry_tmul]
  rfl

/-- **The right marginal transports along a product isomorphism**: tracing out the (transported) left
factor of `(e ⊗ f)·ρ` is `f` applied to the right marginal of `ρ`. Composed from the two halves
`State.reducedRight_congr_tmul_refl` (left factor) and `State.reducedRight_congr_tmul_right`. -/
theorem State.reducedRight_congr_tmul {S S' T T' : QSystem} (e : S ≃ₛ S') (f : T ≃ₛ T')
    (ρ : State (S ⊗ T)) :
    (ρ.congr (QSystem.Iso.tmul e f)).reducedRight = ρ.reducedRight.congr f := by
  rw [State.congr_tmul_eq_congr_congr, State.reducedRight_congr_tmul_right,
    State.reducedRight_congr_tmul_refl]

/-- **The coherent information `I(A⟩B) = H(B) − H(AB)` is invariant under `e ⊗ f`.** -/
theorem coherentInfoOfState_congr_tmul {S S' T T' : QSystem} (e : S ≃ₛ S') (f : T ≃ₛ T')
    (ρ : State (S ⊗ T)) :
    (ρ.congr (QSystem.Iso.tmul e f)).coherentInfoOfState = ρ.coherentInfoOfState := by
  rw [State.coherentInfoOfState_def, State.coherentInfoOfState_def,
    State.reducedRight_congr_tmul, State.vonNeumannEntropy_congr, State.vonNeumannEntropy_congr]

/-! ## Stage B — transport of a state map along a system isomorphism -/

/-- **Transport of a state map along a system isomorphism**: `ρ ↦ e (N (e⁻¹ ρ))`. -/
noncomputable def transportMap {S T : QSystem} (e : S ≃ₛ T) (N : State S → State S) :
    State T → State T :=
  fun ρ => (N (ρ.congr e.symm)).congr e

@[simp] theorem transportMap_apply {S T : QSystem} (e : S ≃ₛ T) (N : State S → State S)
    (ρ : State T) : transportMap e N ρ = (N (ρ.congr e.symm)).congr e := rfl

/-- A transported channel is a channel: conjugate its Kraus family by the isometry. (The existing
`isChannel_congrTransport` says the same but asks `S` and `T` to share a universe, which this
statement does not.) -/
theorem isChannel_transportMap {S T : QSystem} (e : S ≃ₛ T) {N : State S → State S}
    (hN : IsChannel N) : IsChannel (transportMap e N) := by
  obtain ⟨K, hK, hNK⟩ := exists_kraus_of_isChannel hN
  refine isChannel_of_kraus (fun i => e.toIsometry.conjStarAlgEquiv (K i)) ?_ ?_
  · -- completeness transports: Σ (eKe⁻¹)† (eKe⁻¹) = e (Σ K†K) e⁻¹ = e 1 e⁻¹ = 1
    have h1 : ∀ i, (ContinuousLinearMap.adjoint (e.toIsometry.conjStarAlgEquiv (K i))).comp
        (e.toIsometry.conjStarAlgEquiv (K i))
        = e.toIsometry.conjStarAlgEquiv ((ContinuousLinearMap.adjoint (K i)).comp (K i)) := by
      intro i
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, map_mul]
    simp only [h1, ← map_sum, hK, map_one]
  · -- e (Σ K (e⁻¹ρe) K†) e⁻¹ = Σ (eKe⁻¹) ρ (eKe⁻¹)†, since e (e⁻¹ρe) e⁻¹ = ρ
    intro ρ
    rw [transportMap_apply, State.congr_op, hNK, ContinuousLinearMap.krausSumₗ_eq_sum_mul_star,
      ContinuousLinearMap.krausSumₗ_eq_sum_mul_star, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_star]
    congr 2
    exact congrArg State.op (State.congr_congr_symm e ρ)

/-! ## Stage E — the tower is pinned at level one -/

/-- **The tower is pinned at level one**: `E^{⊗1}` is `E`, read through the one-factor collapse
`QSystem.tensorPowOne S : S ≃ₛ S ^⊗ₛ 1`. It cannot be stated as `blockChannel E hE 1 = E`, because
the two sides act on different systems — `S ^⊗ₛ 1` is a tensor product over `Fin 1`, not `S` — and
the collapse is exactly what closes that gap. -/
theorem blockChannel_one {S : QSystem} (E : State S → State S) (hE : IsChannel E) :
    blockChannel E hE 1 = transportMap (QSystem.tensorPowOne S) E := by
  funext ρ
  conv_lhs => rw [← State.congr_congr_symm (QSystem.tensorPowOne S) ρ]
  rw [blockChannel_tensorPowOne_congr, transportMap_apply]

end Wilde.Core.Coding
