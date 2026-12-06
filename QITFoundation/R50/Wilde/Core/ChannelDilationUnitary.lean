/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ToMathlib.Analysis.InnerProductSpace.UnitaryExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.NC.Ch12.Problem12_1
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.QA.Postulates.Evolution
import AxQM.Postulates.API.QuantumChannel
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumCP
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.VonNeumannEntropyMixture
import AxQM.Postulates.API.Qubit
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Core.AppendVec
import QITFoundation.R50.Wilde.Core.ChannelDilationBetween
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.PTraceQ

/-!
# Every channel has a UNITARY dilation with a pure ancilla

Ported from the Apache-2.0 formalization of Wilde's text by the same author, `Wilde/Core/ChannelDilationUnitary.lean`.

`Wilde.Core.exists_stinespring` (`ChannelDilationBetween`) gives every channel a Stinespring
**isometry** `V : S → S ⊗ Env` with `V† V = 1`. Several rows instead bind the **ancilla-unitary**
form: a unitary `U` on `S ⊗ C` and a pure ancilla `ω`, with the channel recovered as
`State.dilatedChannel ρ U ω = Tr_C (U (ρ ⊗ |ω⟩⟨ω|) U†)` (Nielsen & Chuang §8.2.3, Box 8.1;
Wilde §5.2). `exists_dilatedChannel` shows that form exists for every `IsChannel`.

## The construction

`x ↦ x ⊗ ω` embeds `S` isometrically into `S ⊗ Env` (`appendVec`), so `x ⊗ ω ↦ V x` is an
inner-product-preserving map on `range (appendVec)`. Nielsen & Chuang's Exercise 2.67
(`LinearMap.unitaryExtend`) extends it to a unitary of the whole space. Conjugating by that unitary
agrees with conjugating by `V` on product states with the ancilla, because
`ρ ⊗ |ω⟩⟨ω| = appendVec ρ appendVec†` (`tmul_pure_op_eq_conj`), and the partial traces agree by
basis independence (`LinearMap.partialTraceRight_eq_of_basis`).

## The ancilla can be empty

`krausIdxBetween S S` is empty when `S` is trivial, and then no pure ancilla on the Kraus
environment exists. On that branch `State S` is itself empty (`State.nontrivial_space`), so the
conclusion is vacuous and the qubit ancilla serves.
-/

open AxQM ContinuousLinearMap Wilde.Core Wilde.Core.Coding
open scoped TensorProduct InnerProductSpace

namespace Wilde.Core

variable {S T : QSystem}

/-- An isometry `U : S → S ⊗ Env` is the restriction of a unitary on `S ⊗ Env` to the states
`x ⊗ ψ` with a fixed pure ancilla `ψ` (Nielsen & Chuang Exercise 2.67). -/
theorem exists_evolution_comp_appendVec {Env : QSystem} (ψ : PureState Env)
    (U : S.space →L[ℂ] (S ⊗ Env).space) (hUiso : adjoint U ∘L U = 1) :
    ∃ V : Evolution (S ⊗ Env), V.op ∘L appendVec S ψ = U := by
  have hιiso : adjoint (appendVec S ψ) ∘L appendVec S ψ = 1 := adjoint_appendVec_comp_self ψ
  have hinj : Function.Injective ((appendVec S ψ : S.space →L[ℂ] (S ⊗ Env).space) :
      S.space →ₗ[ℂ] (S ⊗ Env).space) := by
    intro a c hac
    have h1 : (adjoint (appendVec S ψ) ∘L appendVec S ψ) a
        = (adjoint (appendVec S ψ) ∘L appendVec S ψ) c := by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      exact congrArg _ hac
    rwa [hιiso, one_apply_eq_self, one_apply_eq_self] at h1
  set f : (LinearMap.range ((appendVec S ψ : S.space →L[ℂ] (S ⊗ Env).space) :
      S.space →ₗ[ℂ] (S ⊗ Env).space)) →ₗ[ℂ] (S ⊗ Env).space :=
    (U : S.space →ₗ[ℂ] (S ⊗ Env).space) ∘ₗ
      (LinearEquiv.ofInjective _ hinj).symm.toLinearMap with hf
  have key : ∀ w : LinearMap.range ((appendVec S ψ : S.space →L[ℂ] (S ⊗ Env).space) :
      S.space →ₗ[ℂ] (S ⊗ Env).space),
      appendVec S ψ ((LinearEquiv.ofInjective _ hinj).symm w) = (w : (S ⊗ Env).space) := by
    intro w
    conv_rhs => rw [← LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective _ hinj) w]
    rfl
  have hfip : ∀ w₁ w₂, inner ℂ (f w₁) (f w₂) = inner ℂ w₁ w₂ := by
    intro w₁ w₂
    show inner ℂ (U ((LinearEquiv.ofInjective _ hinj).symm w₁))
      (U ((LinearEquiv.ofInjective _ hinj).symm w₂)) = inner ℂ w₁ w₂
    rw [(ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self U).mpr hUiso _ _,
      show (inner ℂ w₁ w₂ : ℂ)
        = inner ℂ (w₁ : (S ⊗ Env).space) (w₂ : (S ⊗ Env).space) from rfl,
      ← key w₁, ← key w₂,
      (ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self (appendVec S ψ)).mpr hιiso _ _]
  refine ⟨Evolution.ofLinearIsometryEquiv (f.unitaryExtend hfip), ?_⟩
  ext x
  show (f.unitaryExtend hfip) (appendVec S ψ x) = U x
  have hmem : appendVec S ψ x ∈ LinearMap.range ((appendVec S ψ :
      S.space →L[ℂ] (S ⊗ Env).space) : S.space →ₗ[ℂ] (S ⊗ Env).space) := ⟨x, rfl⟩
  rw [show (appendVec S ψ x) = ((⟨appendVec S ψ x, hmem⟩ :
      LinearMap.range ((appendVec S ψ : S.space →L[ℂ] (S ⊗ Env).space) :
        S.space →ₗ[ℂ] (S ⊗ Env).space)) : (S ⊗ Env).space) from rfl,
    LinearMap.unitaryExtend_apply]
  rw [hf]
  show U ((LinearEquiv.ofInjective _ hinj).symm ⟨appendVec S ψ x, hmem⟩) = U x
  congr 1
  exact (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)

/-- A unitary `V` extending a Stinespring isometry `U` through the ancilla `ψ` dilates the channel
that `U` dilates: `Tr_Env (V (ρ ⊗ |ψ⟩⟨ψ|) V†) = Tr_Env (U ρ U†)`, at any environment basis. -/
theorem dilatedChannel_of_comp_appendVec {Env : QSystem}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ Env.space) (ψ : PureState Env)
    {U : S.space →L[ℂ] (S ⊗ Env).space} {V : Evolution (S ⊗ Env)}
    (hVι : V.op ∘L appendVec S ψ = U) (E : State S → State S)
    (hE : ∀ ρ : State S, (E ρ).op = partialTraceRightQ b (U ∘L ρ.op ∘L adjoint U))
    (ρ : State S) : ρ.dilatedChannel V ψ = E ρ := by
  apply State.ext
  have hop : (V.evolve (ρ ⊗ ψ.toState)).op = U ∘L ρ.op ∘L adjoint U := by
    rw [Evolution.evolve_op, tmul_pure_op_eq_conj, ← hVι, ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [State.dilatedChannel, State.reducedLeft_op, hop, hE ρ]
  apply ContinuousLinearMap.coe_injective
  rw [LinearMap.coe_toContinuousLinearMap, partialTraceRightQ_coe]
  exact LinearMap.partialTraceRight_eq_of_basis _ b _

/-- **Every channel has a unitary dilation with a pure ancilla**: for each `IsChannel E` there are
an environment `C`, a unitary `V` on `S ⊗ C` and a pure state `ω` of `C` with
`E ρ = Tr_C (V (ρ ⊗ |ω⟩⟨ω|) V†)` for every state `ρ` (Nielsen & Chuang §8.2.3; Wilde §5.2). -/
theorem exists_dilatedChannel {E : State S → State S} (h : IsChannel E) :
    ∃ (C : QSystem.{0}) (V : Evolution (S ⊗ C)) (ω : PureState C),
      ∀ ρ : State S, ρ.dilatedChannel V ω = E ρ := by
  obtain ⟨Env, b, U, hUiso, hE⟩ := exists_stinespring h
  by_cases hne : Nonempty (krausIdxBetween S S)
  · obtain ⟨i₀⟩ := hne
    refine ⟨Env, ?_, ⟨b i₀, b.orthonormal.norm_eq_one i₀⟩, ?_⟩
    · exact (exists_evolution_comp_appendVec ⟨b i₀, b.orthonormal.norm_eq_one i₀⟩ U hUiso).choose
    · intro ρ
      exact dilatedChannel_of_comp_appendVec b _
        (exists_evolution_comp_appendVec ⟨b i₀, b.orthonormal.norm_eq_one i₀⟩ U hUiso).choose_spec
        E hE ρ
  · refine ⟨qubit, 1, qubitBasis 0, ?_⟩
    intro ρ
    have := ρ.nontrivial_space
    refine absurd (⟨⟨0, ?_⟩⟩ : Nonempty (krausIdxBetween S S)) hne
    have h1 : 0 < Module.finrank ℂ S.space := Module.finrank_pos
    simpa [Module.finrank_tensorProduct] using Nat.mul_pos h1 h1

end Wilde.Core
