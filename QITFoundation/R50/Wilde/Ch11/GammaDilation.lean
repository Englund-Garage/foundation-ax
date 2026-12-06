/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
-- ctx7-exempt: R50 lane rule 9 forbids network use; every Mathlib name used below was checked
-- against the pinned upstream source under .lake (lane rule 6).
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.API.CompositeMeasurement
import QITFoundation.Postulates.Measurement
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.API.Qudit
import Mathlib.Analysis.InnerProductSpace.PiL2
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.R50.Wilde.Ch11.MeasuredCQKraus
import QITFoundation.R50.Wilde.Core.LeftDilation
import QITFoundation.R50.Wilde.Core.MeasurementKraus

/-!
# Wilde's isometric extension of a measurement with a register copy, register-first

`gammaIsometry m B : (A ⊗ B).space →L (qudit r ⊗ (qudit r ⊗ (A ⊗ B))).space`,
`x ↦ ∑ₖ |k⟩_Z ⊗ |k⟩_{Z'} ⊗ (Mₖ ⊗ 1_B) x` — Wilde's `V = ∑_z |z⟩|z⟩ ⊗ √Γ^z` of §11.9.3
((eq:uncertainty-isometry-V)), built as `LinearMap.leftDilation` so that the register `Z` is the LEFT
factor (the corpus's `condVonNeumannEntropy` conditions on the right factor). `gammaDilated m ρ` is
`V ρ V†` as a `State`, and `gammaDilated_reducedRight_op` computes its `Z'AB`-marginal as the
register-flagged sum of the post-measurement operators (Wilde, *Quantum Information Theory*,
Theorem 11.9.5; Nielsen & Chuang §2.2.8 and §8.2.3 for measurements on a factor and isometric
extensions).

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Ch11/GammaDilation.lean` (Apache-2.0) for the R50
rebuild. `LinearMap.adjoint_coe_clm` is upstream Mathlib's `ContinuousLinearMap.adjoint_toLinearMap`.
-/

open AxQM ContinuousLinearMap InnerProductSpace
open scoped TensorProduct InnerProductSpace

/-- `adjoint (↑M) = ↑(adjoint M)` for a continuous linear map between finite-dimensional spaces. -/
theorem LinearMap.adjoint_coe_clm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (M : E →L[ℂ] F) :
    LinearMap.adjoint (M : E →ₗ[ℂ] F) = (ContinuousLinearMap.adjoint M : F →ₗ[ℂ] E) :=
  ContinuousLinearMap.adjoint_toLinearMap M

namespace Wilde.Ch11

variable {A B : QSystem} {r : ℕ}

/-- The computational basis of the register `qudit r`, typed at the corpus's carrier. -/
noncomputable def regBasis (r : ℕ) : OrthonormalBasis (Fin r) ℂ (qudit r).space :=
  EuclideanSpace.basisFun (Fin r) ℂ

theorem regBasis_apply (r : ℕ) (k : Fin r) : regBasis r k = (quditBasis k).vec :=
  EuclideanSpace.basisFun_apply (Fin r) ℂ k

/-- The blocks `Vₖ = |k⟩_{Z'} ⊗ (Mₖ ⊗ 1_B)` of the Γ-isometry. -/
noncomputable def gammaBlock (m : Measurement (Fin r) A) (B : QSystem) (k : Fin r) :
    (A ⊗ B).space →ₗ[ℂ] (qudit r ⊗ (A ⊗ B)).space :=
  LinearMap.embedLeft (regBasis r) k
    ∘ₗ TensorProduct.map (m.op k : A.space →ₗ[ℂ] A.space) LinearMap.id

/-- **Wilde's isometric extension of the Γ-measurement with a register copy**, register-first:
`x ↦ ∑ₖ |k⟩_Z ⊗ |k⟩_{Z'} ⊗ (Mₖ ⊗ 1_B) x` (Wilde's `V = ∑_z |z⟩|z⟩ ⊗ √Γ^z`, (eq:uncertainty-isometry-V)).
Register-first because `condVonNeumannEntropy` conditions on the right factor. -/
noncomputable def gammaIsometryₗ (m : Measurement (Fin r) A) (B : QSystem) :
    (A ⊗ B).space →ₗ[ℂ] (qudit r ⊗ (qudit r ⊗ (A ⊗ B))).space :=
  LinearMap.leftDilation (regBasis r) (gammaBlock m B)

/-- The adjoint of a block: `Vₖ† = (Mₖ† ⊗ 1) ∘ ⟨k|`. -/
theorem adjoint_gammaBlock (m : Measurement (Fin r) A) (B : QSystem) (k : Fin r) :
    LinearMap.adjoint (gammaBlock m B k)
      = TensorProduct.map ((adjoint (m.op k) : A.space →L[ℂ] A.space) : A.space →ₗ[ℂ] A.space)
          LinearMap.id ∘ₗ LinearMap.restrictLeft (regBasis r) k := by
  rw [gammaBlock]
  refine (LinearMap.adjoint_comp _ _).trans ?_
  congr 1
  · exact (LinearMap.adjoint_tensorMap _ _).trans
      (by rw [LinearMap.adjoint_id, LinearMap.adjoint_coe_clm])
  · exact LinearMap.adjoint_embedLeft _ _

theorem adjoint_gammaIsometryₗ_comp_self (m : Measurement (Fin r) A) (B : QSystem) :
    LinearMap.adjoint (gammaIsometryₗ m B) ∘ₗ gammaIsometryₗ m B = LinearMap.id := by
  rw [gammaIsometryₗ]
  refine (LinearMap.adjoint_leftDilation_comp_self (regBasis r) (gammaBlock m B)).trans ?_
  have hk : ∀ k, LinearMap.adjoint (gammaBlock m B k) ∘ₗ gammaBlock m B k
      = TensorProduct.map ((adjoint (m.op k) ∘L m.op k : A.space →L[ℂ] A.space)
          : A.space →ₗ[ℂ] A.space) LinearMap.id := by
    intro k
    have hmid : LinearMap.restrictLeft (regBasis r) k ∘ₗ (LinearMap.embedLeft (regBasis r) k
        ∘ₗ TensorProduct.map (m.op k : A.space →ₗ[ℂ] A.space) (LinearMap.id : B.space →ₗ[ℂ] B.space))
        = TensorProduct.map (m.op k : A.space →ₗ[ℂ] A.space) (LinearMap.id : B.space →ₗ[ℂ] B.space) := by
      rw [← LinearMap.comp_assoc, LinearMap.restrictLeft_comp_embedLeft, ite_eq_left rfl, LinearMap.id_comp]
    have hraw : (TensorProduct.map ((adjoint (m.op k) : A.space →L[ℂ] A.space) : A.space →ₗ[ℂ] A.space)
          (LinearMap.id : B.space →ₗ[ℂ] B.space) ∘ₗ LinearMap.restrictLeft (regBasis r) k)
        ∘ₗ (LinearMap.embedLeft (regBasis r) k
          ∘ₗ TensorProduct.map (m.op k : A.space →ₗ[ℂ] A.space) (LinearMap.id : B.space →ₗ[ℂ] B.space))
        = TensorProduct.map (((adjoint (m.op k) : A.space →L[ℂ] A.space) : A.space →ₗ[ℂ] A.space)
            ∘ₗ (m.op k : A.space →ₗ[ℂ] A.space)) (LinearMap.id : B.space →ₗ[ℂ] B.space) := by
      rw [LinearMap.comp_assoc, hmid, ← TensorProduct.map_comp, LinearMap.id_comp]
    rw [adjoint_gammaBlock, gammaBlock, ContinuousLinearMap.toLinearMap_comp]
    exact hraw
  simp_rw [hk]
  have hsum : TensorProduct.map (∑ k, ((adjoint (m.op k) ∘L m.op k : A.space →L[ℂ] A.space)
      : A.space →ₗ[ℂ] A.space)) (LinearMap.id : B.space →ₗ[ℂ] B.space)
      = ∑ k, TensorProduct.map ((adjoint (m.op k) ∘L m.op k : A.space →L[ℂ] A.space)
          : A.space →ₗ[ℂ] A.space) LinearMap.id := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp [TensorProduct.sum_tmul]
  have hfin : TensorProduct.map (∑ k, ((adjoint (m.op k) ∘L m.op k : A.space →L[ℂ] A.space)
      : A.space →ₗ[ℂ] A.space)) (LinearMap.id : B.space →ₗ[ℂ] B.space) = LinearMap.id := by
    rw [← ContinuousLinearMap.toLinearMap_sum, m.complete, ContinuousLinearMap.one_def,
      ContinuousLinearMap.coe_id, TensorProduct.map_id]
  exact hsum.symm.trans hfin

/-- The Γ-isometry as a continuous linear map. -/
noncomputable def gammaIsometry (m : Measurement (Fin r) A) (B : QSystem) :
    (A ⊗ B).space →L[ℂ] (qudit r ⊗ (qudit r ⊗ (A ⊗ B))).space :=
  LinearMap.toContinuousLinearMap (gammaIsometryₗ m B)

theorem adjoint_gammaIsometry_comp_self (m : Measurement (Fin r) A) (B : QSystem) :
    adjoint (gammaIsometry m B) ∘L gammaIsometry m B = 1 := by
  apply ContinuousLinearMap.coe_injective
  rw [ContinuousLinearMap.toLinearMap_comp, gammaIsometry, ← LinearMap.adjoint_toContinuousLinearMap,
    LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap]
  exact (adjoint_gammaIsometryₗ_comp_self m B).trans rfl

/-- **The Γ-dilated state** `ω_{ZZ'AB} = V ρ_{AB} V†`. -/
noncomputable def gammaDilated (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    State (qudit r ⊗ (qudit r ⊗ (A ⊗ B))) where
  op := gammaIsometry m B ∘L ρ.op ∘L adjoint (gammaIsometry m B)
  isDensity := ContinuousLinearMap.IsDensityOp.conj_isometry (adjoint_gammaIsometry_comp_self m B)
    ρ.isDensity

theorem gammaDilated_op (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    (gammaDilated m ρ).op = gammaIsometry m B ∘L ρ.op ∘L adjoint (gammaIsometry m B) := rfl

/-- **The `Z'AB`-marginal of the Γ-dilated state** is the register-flagged sum of the
post-measurement operators: `ω_{Z'AB} = ∑ₖ |k⟩⟨k| ⊗ (Mₖ ⊗ 1) ρ (Mₖ ⊗ 1)†`. -/
theorem gammaDilated_reducedRight_op (m : Measurement (Fin r) A) (ρ : State (A ⊗ B)) :
    (gammaDilated m ρ).reducedRight.op
      = ∑ k, TensorProduct.mapL (rankOne ℂ (regBasis r k) (regBasis r k))
          (ContinuousLinearMap.postOp (m.onLeft B).op ρ.op k) := by
  apply ContinuousLinearMap.coe_injective
  rw [State.reducedRight_op, LinearMap.coe_toContinuousLinearMap, gammaDilated_op,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, gammaIsometry,
    ← LinearMap.adjoint_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap,
    LinearMap.coe_toContinuousLinearMap]
  -- `.trans` (not `rw`): the composite carrier `(qudit r ⊗ _).space` is the raw `⊗[ℂ]` carrier the
  -- partial-trace lemmas are stated on only after unfolding `QSystem.compose`.
  refine (LinearMap.partialTraceLeft_eq_of_basis (stdOrthonormalBasis ℂ (qudit r).space)
    (regBasis r) _).trans ?_
  refine (LinearMap.partialTraceLeft_conj_leftDilation (regBasis r) (gammaBlock m B)
    ρ.op.toLinearMap).trans ?_
  rw [ContinuousLinearMap.toLinearMap_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adjoint_gammaBlock, gammaBlock, TensorProduct.mapL_toLinearMap,
    ← LinearMap.embedLeft_comp_comp_restrictLeft]
  -- Pointwise on the raw carrier `A.space ⊗[ℂ] B.space`: upstream `mapL f g` is
  -- `f.rTensor ∘L g.lTensor`, not definitionally `map f g`, and `(A ⊗ B).space` matches the raw
  -- carrier only up to unfolding, so the operator-level `rw` chain of the source does not fire.
  have hM : ∀ z : A.space ⊗[ℂ] B.space, TensorProduct.mapL (m.op k) (1 : B.space →L[ℂ] B.space) z
      = TensorProduct.map (m.op k : A.space →ₗ[ℂ] A.space) LinearMap.id z := fun z ↦
    LinearMap.congr_fun (TensorProduct.mapL_toLinearMap (m.op k) (1 : B.space →L[ℂ] B.space)) z
  have hMadj : ∀ z : A.space ⊗[ℂ] B.space,
      adjoint (TensorProduct.mapL (m.op k) (1 : B.space →L[ℂ] B.space)) z
        = TensorProduct.map ((adjoint (m.op k) : A.space →L[ℂ] A.space) : A.space →ₗ[ℂ] A.space)
            LinearMap.id z := by
    intro z
    rw [TensorProduct.adjoint_mapL, ContinuousLinearMap.adjoint_one]
    exact LinearMap.congr_fun (TensorProduct.mapL_toLinearMap _ (1 : B.space →L[ℂ] B.space)) z
  have hpost : ∀ y : A.space ⊗[ℂ] B.space,
      ContinuousLinearMap.postOp (m.onLeft B).op ρ.op k y
        = TensorProduct.map (m.op k : A.space →ₗ[ℂ] A.space) LinearMap.id
            (ρ.op (TensorProduct.map ((adjoint (m.op k) : A.space →L[ℂ] A.space)
              : A.space →ₗ[ℂ] A.space) LinearMap.id y)) := fun y ↦
    (hM (ρ.op (adjoint (TensorProduct.mapL (m.op k) (1 : B.space →L[ℂ] B.space)) y))).trans
      (congrArg (fun z ↦ TensorProduct.map (m.op k : A.space →ₗ[ℂ] A.space) LinearMap.id (ρ.op z))
        (hMadj y))
  refine LinearMap.ext fun x ↦ ?_
  exact congrArg (LinearMap.embedLeft (regBasis r) k) (hpost _).symm

end Wilde.Ch11
