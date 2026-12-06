import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.NC.Ch11.Theorem11_15
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.CompositeStateEvolution
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.QA.Postulates.Evolution
import AxQM.Postulates.API.PartialTraceReassoc
import QITFoundation.R50.QA.Postulates.SystemIso
import AxQM.Postulates.API.QuantumChannel
import QITFoundation.R50.Wilde.Core.TensorChannelExt

/-!
# Tensor channel dilation

Ported from the Apache-2.0 formalization of Wilde's text by the same author. Adjoining an ancilla, conjugating,
and tracing out are linear operations. Product-state agreement therefore determines the
extension on all states, including entangled states (N&C §8.2.3; Wilde §5.2).
-/

namespace Wilde.Core

open AxQM
open scoped TensorProduct

variable {S T A B C : QSystem}

/-- Tensoring a fixed operator on the right is linear in the left slot. -/
noncomputable def mapLRightHom (Y : T.space →L[ℂ] T.space) :
    (S.space →L[ℂ] S.space) →ₗ[ℂ] ((S ⊗ T).space →L[ℂ] (S ⊗ T).space) where
  toFun X := TensorProduct.mapL X Y
  map_add' _ _ := TensorProduct.mapL_add_left _ _ _
  map_smul' _ _ := TensorProduct.mapL_smul_left _ _ _

/-- Two-sided multiplication by fixed operators is linear. -/
noncomputable def conjHom {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (W V : F →L[ℂ] F) : (F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F) where
  toFun X := W.comp (X.comp V)
  map_add' _ _ := by
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' _ _ := by
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, RingHom.id_apply]

/-- Partial trace over the right factor as a linear map of continuous operators. -/
noncomputable def traceOutHom (S T : QSystem) :
    ((S ⊗ T).space →L[ℂ] (S ⊗ T).space) →ₗ[ℂ] (S.space →L[ℂ] S.space) :=
  (LinearMap.toContinuousLinearMap : (S.space →ₗ[ℂ] S.space) ≃ₗ[ℂ]
    (S.space →L[ℂ] S.space)).toLinearMap
    ∘ₗ (LinearMap.partialTraceRightLM (stdOrthonormalBasis ℂ T.space))
    ∘ₗ ((LinearMap.toContinuousLinearMap :
          (S.space ⊗[ℂ] T.space →ₗ[ℂ] S.space ⊗[ℂ] T.space) ≃ₗ[ℂ]
            (S.space ⊗[ℂ] T.space →L[ℂ] S.space ⊗[ℂ] T.space)).symm.toLinearMap)

/-- The left conjugating operator of the dilation. -/
noncomputable def dilW (A : QSystem) (U : Evolution (B ⊗ C)) :
    ((A ⊗ B) ⊗ C).space →L[ℂ] ((A ⊗ B) ⊗ C).space :=
  ((QSystem.assoc A B C).toIsometry.toContinuousLinearEquiv : _ →L[ℂ] _).comp
    ((((Evolution.id (S := A)).tmul U).op).comp
      ((QSystem.assoc A B C).symm.toIsometry.toContinuousLinearEquiv : _ →L[ℂ] _))

/-- The right conjugating operator, explicitly matching state transport. -/
noncomputable def dilV (A : QSystem) (U : Evolution (B ⊗ C)) :
    ((A ⊗ B) ⊗ C).space →L[ℂ] ((A ⊗ B) ⊗ C).space :=
  ((QSystem.assoc A B C).symm.toIsometry.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
    ((ContinuousLinearMap.adjoint (((Evolution.id (S := A)).tmul U).op)).comp
      ((QSystem.assoc A B C).toIsometry.symm.toContinuousLinearEquiv : _ →L[ℂ] _))

/-- Adjoin the pure ancilla, conjugate, and trace out the ancilla. -/
noncomputable def dilationSuper (A : QSystem) (U : Evolution (B ⊗ C)) (ω : PureState C) :
    ((A ⊗ B).space →L[ℂ] (A ⊗ B).space) →ₗ[ℂ]
      ((A ⊗ B).space →L[ℂ] (A ⊗ B).space) :=
  (traceOutHom (A ⊗ B) C)
    ∘ₗ (conjHom (dilW A U) (dilV A U))
    ∘ₗ (mapLRightHom (S := A ⊗ B) (T := C) ω.toState.op)

/-- The linear superoperator computes the state-level dilation. -/
theorem op_dilatedChannelOnRight (ρ : State (A ⊗ B)) (U : Evolution (B ⊗ C)) (ω : PureState C) :
    (ρ.dilatedChannelOnRight U ω).op = dilationSuper A U ω ρ.op := by
  unfold State.dilatedChannelOnRight dilationSuper dilW dilV traceOutHom conjHom mapLRightHom
  rw [State.reducedLeft_op, State.congr_op, Evolution.evolve_op, State.congr_op, State.tmul_op]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_coe, LinearMap.partialTraceRightLM,
    LinearIsometryEquiv.conjStarAlgEquiv_apply, ContinuousLinearMap.comp_assoc]
  rfl

/-- Dilation on a product state leaves the reference factor untouched. -/
theorem dilatedChannelOnRight_tmul (ρ : State A) (σ : State B) (U : Evolution (B ⊗ C))
    (ω : PureState C) :
    (ρ.tmul σ).dilatedChannelOnRight U ω = ρ.tmul (σ.dilatedChannel U ω) := by
  unfold State.dilatedChannelOnRight State.dilatedChannel
  rw [State.congr_assoc_symm_tmul_tmul, Evolution.tmul_evolve, Evolution.evolve_id,
    State.reducedLeft_congr_assoc_tmul]

/-- A channel agreeing with the dilation on products agrees on every state. -/
theorem eq_dilatedChannelOnRight_of_forall_tmul {A B E : QSystem} {N : State B → State B}
    {NA : State (A ⊗ B) → State (A ⊗ B)} (hNA : IsChannel NA)
    (hprod : ∀ (ρ : State A) (τ : State B), NA (ρ.tmul τ) = ρ.tmul (N τ))
    (U : Evolution (B ⊗ E)) (ω : PureState E)
    (hU : ∀ ρ : State B, ρ.dilatedChannel U ω = N ρ) (σ : State (A ⊗ B)) :
    NA σ = σ.dilatedChannelOnRight U ω := by
  obtain ⟨Φ, -, -, hΦ⟩ := hNA
  have hEq : Φ = dilationSuper A U ω := by
    refine superoperator_ext_of_forall_tmul (fun ρ τ => ?_)
    have h1 : Φ (TensorProduct.mapL ρ.op τ.op) = (NA (ρ.tmul τ)).op := by
      rw [← State.tmul_op, hΦ]
    have h2 : dilationSuper A U ω (TensorProduct.mapL ρ.op τ.op)
        = ((ρ.tmul τ).dilatedChannelOnRight U ω).op := by
      rw [← State.tmul_op, ← op_dilatedChannelOnRight]
    rw [h1, h2, hprod ρ τ, dilatedChannelOnRight_tmul, hU]
  apply State.ext
  rw [hΦ, hEq, op_dilatedChannelOnRight]

end Wilde.Core
