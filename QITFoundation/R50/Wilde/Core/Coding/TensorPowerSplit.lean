import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import AxQM.Postulates.API.SystemIsoComm
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.QA.Postulates.API.TensorPowSplit
import AxQM.Postulates.Composite
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo
import QITFoundation.R50.Wilde.Core.Coding.CongrChannel
import QITFoundation.R50.Wilde.Core.Coding.TensorPower

/-! # The block split intertwines the Kraus power with the tensor of its two sub-blocks

Ported from the Wilde formalization `Wilde/Core/Coding/TensorPowerSplit.lean` (Apache-2.0); Wilde, *Quantum
Information Theory*, Part V (memoryless `n`-use channels), N&C §2.1.7 (tensor products of operators)
and Theorem 8.1 (operator-sum representation).

The block split `QSystem.tensorPowAdd S m n : S ^⊗ₛ (m + n) ≃ₛ (S ^⊗ₛ m) ⊗ (S ^⊗ₛ n)` conjugates the
Kraus operator `krausPow A (m + n) k = ⨂ᵢ A (k i)` to
`krausPow A m (k ∘ castAdd) ⊗ krausPow A n (k ∘ natAdd)`. Reindexing the Kraus words along
`Fin.append` (`splitWordEquiv`) turns the joint Kraus sum into the product family's Kraus sum, so the
`(m + n)`-use channel acts blockwise on states that are products across the block boundary
(`blockChannel_tensorPowAdd_congr`), and the one-use channel read through the one-factor collapse is
the channel itself (`blockChannel_tensorPowOne_congr`).

Adaptation to ax-foundations: `S ^⊗ₛ n` lives on the Hilbert synonym
`PiTensorProduct.HilbertTensor ℂ (fun _ : Fin n => S.space)`. The original's pure-tensor
extensionality `ContinuousLinearMap.ext_tprod` is stated for `⨂[ℂ] _, S.space` with a different
(not definitionally equal) norm, so it is replaced by `R50Aux.tensorPow_clm_ext`, proved from
`HilbertTensor.induction_on`. The product vector `⨂ₜ i, f i` of `S ^⊗ₛ n` and the raw tensor
`(S ^⊗ₛ m).space ⊗[ℂ] (S ^⊗ₛ n).space` agree with the `QSystem` spellings only up to unfolding
`QSystem.tensorPow` and `QSystem.compose`, which `rw` does not do. The proofs therefore fix one
spelling with `show`, rewrite only with lemmas stated in that spelling, and close the remaining
instance-path gaps with `rfl`/`exact`.
-/

namespace Wilde.Core.Coding

open AxQM
open scoped TensorProduct

noncomputable section

universe u

variable {S : QSystem} {κ : Type*}

namespace R50Aux

/-- Continuous linear maps out of a Hilbert tensor product agree if they agree on pure tensors. -/
theorem hilbertTensor_clm_ext {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, FiniteDimensional ℂ (E i)] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {F G : PiTensorProduct.HilbertTensor ℂ E →L[ℂ] W}
    (h : ∀ x : Π i, E i, F (PiTensorProduct.HilbertTensor.tprod ℂ x)
      = G (PiTensorProduct.HilbertTensor.tprod ℂ x)) : F = G := by
  refine ContinuousLinearMap.ext fun z => ?_
  induction z using PiTensorProduct.HilbertTensor.induction_on with
  | smul_tprod r x => rw [map_smul, map_smul, h]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- **Pure-tensor extensionality on `S ^⊗ₛ n`**: continuous linear maps out of the `n`-fold tensor
power agree if they agree on every product vector `⨂ᵢ f i`. -/
theorem tensorPow_clm_ext {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {F G : (S ^⊗ₛ n).space →L[ℂ] W}
    (h : ∀ f : Fin n → S.space, F (⨂ₜ[ℂ] i, f i) = G (⨂ₜ[ℂ] i, f i)) : F = G :=
  ContinuousLinearMap.ext_tprod h

/-- The Kraus power acts factorwise on a product vector of `S ^⊗ₛ n`. -/
theorem krausPow_tprod (A : κ → S.space →L[ℂ] S.space) (n : ℕ) (k : Fin n → κ)
    (f : Fin n → S.space) :
    krausPow A n k (⨂ₜ[ℂ] i, f i) = ⨂ₜ[ℂ] i, A (k i) (f i) :=
  PiTensorProduct.mapCLM_tprod (fun i => A (k i)) f

end R50Aux

/-- **The block split carries a Kraus power to the tensor of its two sub-blocks.**

`V (K_k x) = (K_{k∘castAdd} ⊗ K_{k∘natAdd}) (V x)`, where `V` is `QSystem.tensorPowAdd S m n` and
`K_k = krausPow A n k`. The first `m` letters of the index word drive the left block and the last
`n` drive the right one: the index bookkeeping of `QSystem.tensorPowAdd_toIsometry_tprod`, lifted
from vectors to operators. -/
theorem tensorPowAdd_krausPow_apply (A : κ → S.space →L[ℂ] S.space) (m n : ℕ)
    (k : Fin (m + n) → κ) (x : (S ^⊗ₛ (m + n)).space) :
    (QSystem.tensorPowAdd S m n).toIsometry (krausPow A (m + n) k x)
      = TensorProduct.mapL (krausPow A m (fun i => k (Fin.castAdd n i)))
          (krausPow A n (fun j => k (Fin.natAdd m j)))
          ((QSystem.tensorPowAdd S m n).toIsometry x) := by
  have key :
      ((QSystem.tensorPowAdd S m n).toIsometry.toContinuousLinearEquiv.toContinuousLinearMap
          : (S ^⊗ₛ (m + n)).space →L[ℂ] ((S ^⊗ₛ m) ⊗ (S ^⊗ₛ n)).space)
          ∘L krausPow A (m + n) k
        = TensorProduct.mapL (krausPow A m (fun i => k (Fin.castAdd n i)))
            (krausPow A n (fun j => k (Fin.natAdd m j)))
          ∘L ((QSystem.tensorPowAdd S m n).toIsometry.toContinuousLinearEquiv.toContinuousLinearMap
              : (S ^⊗ₛ (m + n)).space →L[ℂ] ((S ^⊗ₛ m) ⊗ (S ^⊗ₛ n)).space) := by
    refine R50Aux.tensorPow_clm_ext fun f => ?_
    show (QSystem.tensorPowAdd S m n).toIsometry (krausPow A (m + n) k (⨂ₜ[ℂ] i, f i))
      = TensorProduct.mapL (krausPow A m (fun i => k (Fin.castAdd n i)))
          (krausPow A n (fun j => k (Fin.natAdd m j)))
          ((QSystem.tensorPowAdd S m n).toIsometry (⨂ₜ[ℂ] i, f i))
    rw [R50Aux.krausPow_tprod, QSystem.tensorPowAdd_toIsometry_tprod,
      QSystem.tensorPowAdd_toIsometry_tprod]
    -- `mapL_tmul` is stated on `(S ^⊗ₛ m).space ⊗[ℂ] (S ^⊗ₛ n).space`; `refine` crosses to the
    -- `⨂[ℂ] _ ⊗[ℂ] ⨂[ℂ] _` spelling of the goal by a default-transparency defeq check.
    refine Eq.symm ((TensorProduct.mapL_tmul _ _ _ _).trans ?_)
    rw [R50Aux.krausPow_tprod, R50Aux.krausPow_tprod]
    rfl
  exact DFunLike.congr_fun key x

/-- **The index-word split as an equivalence.** An index word for `m + n` sites is exactly a pair of
an `m`-word and an `n`-word: restriction along `Fin.castAdd` and `Fin.natAdd` in one direction,
`Fin.append` in the other. This is `(Fin.appendEquiv m n).symm` from upstream Mathlib. -/
abbrev splitWordEquiv (κ : Type*) (m n : ℕ) : (Fin (m + n) → κ) ≃ (Fin m → κ) × (Fin n → κ) :=
  (Fin.appendEquiv m n).symm

/-- **A product Kraus family acts on a product operator factorwise**:
`Σ_{i,j} (F_i ⊗ G_j) (X ⊗ Y) (F_i ⊗ G_j)† = (Σ_i F_i X F_i†) ⊗ (Σ_j G_j Y G_j†)`. -/
theorem krausSumₗ_mapL_prod {A B : QSystem} {ι κ' : Type*} [Fintype ι] [Fintype κ']
    (F : ι → A.space →L[ℂ] A.space) (G : κ' → B.space →L[ℂ] B.space)
    (X : A.space →L[ℂ] A.space) (Y : B.space →L[ℂ] B.space) :
    ContinuousLinearMap.krausSumₗ (fun p : ι × κ' => TensorProduct.mapL (F p.1) (G p.2))
        (TensorProduct.mapL X Y)
      = TensorProduct.mapL (ContinuousLinearMap.krausSumₗ F X)
          (ContinuousLinearMap.krausSumₗ G Y) := by
  classical
  rw [ContinuousLinearMap.krausSumₗ_apply, ContinuousLinearMap.krausSumₗ_apply,
    ContinuousLinearMap.krausSumₗ_apply, Fintype.sum_prod_type, TensorProduct.mapL_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.mapL_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [TensorProduct.mapL_adjoint, TensorProduct.mapL_comp]

/-- **The block split conjugates the Kraus power to the tensor of its two sub-blocks**: because the
split is an isometric equivalence, `V K_w V⁻¹` is `K_{w∘castAdd} ⊗ K_{w∘natAdd}`. This is the form a
Kraus sum consumes, since `conjStarAlgEquiv` is a ⋆-algebra map. -/
theorem tensorPowAdd_conj_krausPow (A : κ → S.space →L[ℂ] S.space) (m n : ℕ)
    (k : Fin (m + n) → κ) :
    (QSystem.tensorPowAdd S m n).toIsometry.conjStarAlgEquiv (krausPow A (m + n) k)
      = TensorProduct.mapL (krausPow A m fun i => k (Fin.castAdd n i))
          (krausPow A n fun j => k (Fin.natAdd m j)) := by
  refine ContinuousLinearMap.ext fun y => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    tensorPowAdd_krausPow_apply A m n k ((QSystem.tensorPowAdd S m n).toIsometry.symm y),
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- **The joint Kraus sum, conjugated by the block split, is the product family's Kraus sum**: the
per-word intertwining `tensorPowAdd_conj_krausPow`, plus the `Fin.append` reindexing of the word sum
as the independent double sum. -/
theorem conj_krausSum_krausPow [Fintype κ] (A : κ → S.space →L[ℂ] S.space) (m n : ℕ)
    (X : (S ^⊗ₛ (m + n)).space →L[ℂ] (S ^⊗ₛ (m + n)).space) :
    (QSystem.tensorPowAdd S m n).toIsometry.conjStarAlgEquiv
        (ContinuousLinearMap.krausSumₗ (krausPow A (m + n)) X)
      = ContinuousLinearMap.krausSumₗ (fun p : (Fin m → κ) × (Fin n → κ) =>
            TensorProduct.mapL (krausPow A m p.1) (krausPow A n p.2))
          ((QSystem.tensorPowAdd S m n).toIsometry.conjStarAlgEquiv X) := by
  classical
  rw [ContinuousLinearMap.krausSumₗ_eq_sum_mul_star, map_sum]
  -- The right side's argument is typed at `((S ^⊗ₛ m) ⊗ (S ^⊗ₛ n)).space`, its Kraus family at
  -- `(S ^⊗ₛ m).space ⊗[ℂ] (S ^⊗ₛ n).space`; `rw` cannot abstract it, `Eq.trans` unifies it.
  refine Eq.trans ?_ (ContinuousLinearMap.krausSumₗ_eq_sum_mul_star _ _).symm
  refine Fintype.sum_equiv (splitWordEquiv κ m n) _ _ fun k => ?_
  rw [map_mul, map_mul, map_star, tensorPowAdd_conj_krausPow]
  rfl

/-- **The one-factor collapse conjugates an operator to its one-site Kraus power**: `tensorPowOne`
sends `v` to the one-factor product vector, so conjugation by it turns `A a` into
`krausPow A 1 (fun _ => a)`. -/
theorem tensorPowOne_conj_krausPow (A : κ → S.space →L[ℂ] S.space) (a : κ) :
    (QSystem.tensorPowOne S).toIsometry.conjStarAlgEquiv (A a) = krausPow A 1 (fun _ => a) := by
  refine R50Aux.tensorPow_clm_ext fun f => ?_
  show (QSystem.tensorPowOne S).toIsometry
      ((A a) ((QSystem.tensorPowOne S).toIsometry.symm (⨂ₜ[ℂ] i, f i)))
    = krausPow A 1 (fun _ => a) (⨂ₜ[ℂ] i, f i)
  rw [R50Aux.krausPow_tprod]
  have h : (QSystem.tensorPowOne S).toIsometry.symm (⨂ₜ[ℂ] i, f i) = f 0 := by
    refine ((QSystem.tensorPowOne S).toIsometry.symm_apply_eq).mpr ?_
    rw [QSystem.tensorPowOne_toIsometry_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  rw [h, QSystem.tensorPowOne_toIsometry_apply]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]

/-- **The one-site Kraus sum, conjugated by the one-factor collapse**: the `n = 1` companion of
`conj_krausSum_krausPow`; the reindexing is `Equiv.funUnique` rather than `Fin.append`. -/
theorem conj_krausSum_one [Fintype κ] (A : κ → S.space →L[ℂ] S.space)
    (X : S.space →L[ℂ] S.space) :
    (QSystem.tensorPowOne S).toIsometry.conjStarAlgEquiv (ContinuousLinearMap.krausSumₗ A X)
      = ContinuousLinearMap.krausSumₗ (krausPow A 1)
          ((QSystem.tensorPowOne S).toIsometry.conjStarAlgEquiv X) := by
  classical
  rw [ContinuousLinearMap.krausSumₗ_eq_sum_mul_star, map_sum,
    ContinuousLinearMap.krausSumₗ_eq_sum_mul_star]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) κ).symm _ _ fun a => ?_
  rw [map_mul, map_mul, map_star, tensorPowOne_conj_krausPow]
  rfl

/-- **The block channel splits across `tensorPowAdd`, at the state tier.** The `(m + n)`-use
channel applied to a state that is a product across the block boundary acts blockwise. -/
theorem blockChannel_tensorPowAdd_congr {E : State S → State S} (hE : IsChannel E) (m n : ℕ)
    (ρ : State (S ^⊗ₛ m)) (σ : State (S ^⊗ₛ n)) :
    ((blockChannel E hE (m + n))
        ((ρ.tmul σ).congr (QSystem.tensorPowAdd S m n).symm)).congr (QSystem.tensorPowAdd S m n)
      = (blockChannel E hE m ρ).tmul (blockChannel E hE n σ) := by
  classical
  apply State.ext
  rw [State.congr_op]
  show (QSystem.tensorPowAdd S m n).toIsometry.conjStarAlgEquiv
      (ContinuousLinearMap.krausSumₗ
        (krausPow (Classical.choose (exists_kraus_of_isChannel hE)) (m + n))
        ((ρ.tmul σ).congr (QSystem.tensorPowAdd S m n).symm).op) = _
  rw [conj_krausSum_krausPow, ← State.congr_op, State.congr_congr_symm, State.tmul_op,
    krausSumₗ_mapL_prod]
  rfl

/-- **The tower is pinned at level one, at the state tier.** The one-use channel read through the
one-factor collapse `QSystem.tensorPowOne S : S ≃ₛ S ^⊗ₛ 1` is `E`. It cannot be stated as
`blockChannel E hE 1 = E`, because `S ^⊗ₛ 1` is a tensor product over `Fin 1` and not `S`. -/
theorem blockChannel_tensorPowOne_congr {E : State S → State S} (hE : IsChannel E) (ρ : State S) :
    blockChannel E hE 1 (ρ.congr (QSystem.tensorPowOne S))
      = (E ρ).congr (QSystem.tensorPowOne S) := by
  classical
  apply State.ext
  rw [State.congr_op, (Classical.choose_spec (exists_kraus_of_isChannel hE)).2]
  show (ContinuousLinearMap.krausSumₗ
      (krausPow (Classical.choose (exists_kraus_of_isChannel hE)) 1)
      (ρ.congr (QSystem.tensorPowOne S)).op) = _
  rw [State.congr_op, ← conj_krausSum_one]

/-- **A state map transported along a system isomorphism is a channel**: relabel back along
`e.symm`, run `N`, relabel forward along `e` (`isChannelTo_congr`, `IsChannelTo.comp`). -/
theorem isChannel_congrTransport {A B : QSystem.{u}} (e : A ≃ₛ B) {N : State A → State A}
    (hN : IsChannel N) : IsChannel (fun ρ => (N (ρ.congr e.symm)).congr e) := by
  have h := IsChannelTo.comp
    (IsChannelTo.comp (isChannelTo_congr e.symm) (isChannelTo_of_isChannel hN))
    (isChannelTo_congr e)
  exact isChannel_of_isChannelTo h

end

end Wilde.Core.Coding
