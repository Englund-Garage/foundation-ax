/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Written from Nielsen & Chuang and Wilde on upstream Mathlib.
-/
import AxQM.Postulates.PiTensor
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.PiTensorProduct.InnerProduct
import AxQM.Postulates.StateSpace
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import AxQM.Postulates.PiTensorState

/-!
# Product states of finitely many systems

If system `i` is prepared in `ρ i`, the composite is in `⨂ i, ρ i` (Nielsen & Chuang §2.4.2,
Postulate 4 in density-operator form; Wilde §3.7.4 and Definition 4.3.1, extended to finitely many factors).

* `State.piTensor ρ` and `PureState.piTensor ψ`, both with notation `⨂ₚ i, ρ i`.
-/

open scoped InnerProductSpace

namespace AxQM

variable {ι : Type*} [Fintype ι] {S : ι → QSystem}

/-- `⨂ₚ i, ρ i` is the product state. -/
notation3:100 "⨂ₚ "(...)", "r:(scoped f => State.piTensor f) => r

/-- `⨂ₚ i, ψ i` is the product pure state. -/
notation3:100 "⨂ₚ "(...)", "r:(scoped f => PureState.piTensor f) => r

-- provenance: N&C §2.1.7 (relabelling the factors of a tensor product is unitary); new: Mathlib's
-- `PiTensorProduct.reindex`, an isometry by the inner product on pure tensors
-- (`HilbertTensor.inner_tprod`, Mathlib `Equiv.prod_comp`, `LinearEquiv.isometryOfInner`).
variable {κ : Type*} [Fintype κ] in
/-- Reindexing the factors of a Hilbert tensor product along `e : ι ≃ κ` is a linear isometry. -/
noncomputable def QSystem.piTensorReindexIsometry (e : ι ≃ κ) (S : ι → QSystem) :
    PiTensorProduct.HilbertTensor ℂ (fun i => (S i).space) ≃ₗᵢ[ℂ]
      PiTensorProduct.HilbertTensor ℂ (fun j => (S (e.symm j)).space) :=
  let L : PiTensorProduct.HilbertTensor ℂ (fun i => (S i).space) ≃ₗ[ℂ]
      PiTensorProduct.HilbertTensor ℂ (fun j => (S (e.symm j)).space) :=
    (PiTensorProduct.HilbertTensor.ofTensor ℂ _).symm ≪≫ₗ
      PiTensorProduct.reindex ℂ (fun i => (S i).space) e ≪≫ₗ
      PiTensorProduct.HilbertTensor.ofTensor ℂ _
  have hL : ∀ x : Π i, (S i).space, L (PiTensorProduct.HilbertTensor.tprod ℂ x) =
      PiTensorProduct.HilbertTensor.tprod ℂ (fun j => x (e.symm j)) := fun x => by
    change PiTensorProduct.HilbertTensor.ofTensor ℂ _
      (PiTensorProduct.reindex ℂ (fun i => (S i).space) e (PiTensorProduct.tprod ℂ x)) =
      PiTensorProduct.HilbertTensor.ofTensor ℂ _ (PiTensorProduct.tprod ℂ (fun j => x (e.symm j)))
    rw [PiTensorProduct.reindex_tprod]
  L.isometryOfInner fun z w => by
    induction z using PiTensorProduct.HilbertTensor.induction_on with
    | smul_tprod r x =>
      induction w using PiTensorProduct.HilbertTensor.induction_on with
      | smul_tprod s y =>
        rw [map_smul, map_smul, inner_smul_left, inner_smul_left, inner_smul_right,
          inner_smul_right, hL, hL, PiTensorProduct.HilbertTensor.inner_tprod,
          PiTensorProduct.HilbertTensor.inner_tprod,
          Equiv.prod_comp e.symm (fun i => ⟪x i, y i⟫_ℂ)]
      | add w w' hw hw' => rw [map_add, inner_add_right, inner_add_right, hw, hw']
    | add z z' hz hz' => rw [map_add, inner_add_left, inner_add_left, hz, hz']

end AxQM
