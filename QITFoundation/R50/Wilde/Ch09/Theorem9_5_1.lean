/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ToMathlib.Analysis.InnerProductSpace.RankOneTrace
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.R50.Wilde.Ch09.Definition9_5_1
import QITFoundation.R50.Wilde.Core.Coding.CapacityBetween
import QITFoundation.R50.Wilde.Core.Coding.ChannelOnLeft
import QITFoundation.R50.Wilde.Core.Coding.ChannelTo

/-!
# Wilde Theorem 9.5.1 — `F_e = Σ_m |Tr{ρ K^m}|²`

Ported from the Wilde formalization (Apache-2.0). `wilde-ch09-distance-measures.tex:2344–2401`.

## The book's route, and why this file does not take it

Wilde proves it by *first* invoking purification independence, then specialising to the canonical
purification `(I_R ⊗ √ρ)|Γ⟩` and using `⟨Γ|(I ⊗ X)|Γ⟩ = Tr{X}`.

That detour is avoidable. `⟨ψ|(K ⊗ I)|ψ⟩ = Tr{ρK}` holds for **any** purification — it is the
defining duality of the partial trace — so the theorem can be proved directly at an arbitrary `ψ`,
with no independence assumed. Full purification independence then follows as a COROLLARY rather than
being a prerequisite, which is the reverse of the book's order.
-/

namespace Wilde.Ch09

open AxQM Wilde.Core ContinuousLinearMap
open scoped TensorProduct

variable {S R : QSystem}

/-- **Step A.** The Kraus expansion collapses to a sum of squared diagonal matrix elements:
`F_e = Σ_i |⟨ψ|(K_i ⊗ 1)|ψ⟩|²`. This is Wilde's first display chain (tex:2358–2377), and it needs
nothing about purifications. -/
theorem entanglementFidelityAt_eq_sum_normSq (N : State S → State S) (hN : IsChannelTo N)
    (ψ : PureState (S ⊗ R)) :
    entanglementFidelityAt N hN ψ
      = ∑ i, ‖inner ℂ ψ.vec (Wilde.Core.Coding.channelOnLeftKraus (B := R) N hN i ψ.vec)‖ ^ 2 := by
  classical
  set E := Wilde.Core.Coding.channelOnLeftKraus (B := R) N hN with hE
  have hop : (Wilde.Core.Coding.channelOnLeft N hN ψ.toState).op
      = krausSumₗ E ψ.toState.op := rfl
  have hterm : ∀ i, inner ℂ ψ.vec ((E i ∘L ψ.toState.op ∘L adjoint (E i)) ψ.vec)
      = ((‖inner ℂ ψ.vec (E i ψ.vec)‖ : ℝ) : ℂ) ^ 2 := by
    intro i
    have happ : (E i ∘L ψ.toState.op ∘L adjoint (E i)) ψ.vec
        = inner ℂ ψ.vec (adjoint (E i) ψ.vec) • (E i ψ.vec) := by
      simp [PureState.toState_op, ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
        map_smul]
    have hconj : inner ℂ ψ.vec (adjoint (E i) ψ.vec)
        = (starRingEnd ℂ) (inner ℂ ψ.vec (E i ψ.vec)) := by
      rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    rw [happ, inner_smul_right, hconj, RCLike.conj_mul]
    norm_cast
  rw [entanglementFidelityAt, hop, ContinuousLinearMap.krausSumₗ_apply,
    _root_.sum_apply, inner_sum]
  rw [Finset.sum_congr rfl fun i _ => hterm i, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp [← Complex.ofReal_pow]

/-- **Step B.** `⟨ψ|(K ⊗ 1)|ψ⟩ = Tr{K ρ}` where `ρ` is the reduced state on the system factor.

This is the step Wilde routes through the canonical purification and `⟨Γ|(I⊗X)|Γ⟩ = Tr{X}`. It needs
neither: it is the DEFINING DUALITY of the partial trace,
`LinearMap.trace_tensorMap_id_comp_eq_trace_comp_partialTraceRight`, and so holds at an ARBITRARY
purification — indeed at an arbitrary pure state, purifying or not. -/
theorem inner_channelOnLeftKraus_eq_trace (N : State S → State S) (hN : IsChannelTo N)
    (ψ : PureState (S ⊗ R)) (i : Wilde.Core.Coding.krausIdxBetween S S) :
    inner ℂ ψ.vec (Wilde.Core.Coding.channelOnLeftKraus (B := R) N hN i ψ.vec)
      = LinearMap.trace ℂ S.space
          ((Classical.choose (Wilde.Core.Coding.exists_kraus_of_isChannelTo hN) i).toLinearMap
            ∘ₗ (ψ.toState.reducedLeft.op : S.space →L[ℂ] S.space).toLinearMap) := by
  classical
  -- ⟨ψ, A ψ⟩ = tr(|ψ⟩⟨ψ| A), then cyclicity puts A first.
  rw [← InnerProductSpace.trace_rankOne_self_comp ψ.vec
      (Wilde.Core.Coding.channelOnLeftKraus (B := R) N hN i),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm']
  set K := Classical.choose (Wilde.Core.Coding.exists_kraus_of_isChannelTo hN) with hK
  have hA : LinearMap.partialTraceRight (stdOrthonormalBasis ℂ R.space)
        (ψ.toState.op.toLinearMap : S.space ⊗[ℂ] R.space →ₗ[ℂ] S.space ⊗[ℂ] R.space)
      = ψ.toState.reducedLeft.op.toLinearMap := by
    rw [State.reducedLeft_op, LinearMap.coe_toContinuousLinearMap]
  -- The duality is stated on `S.space ⊗[ℂ] R.space`; the goal lives on `(S ⊗ R).space`, where
  -- `channelOnLeftKraus N hN i` is `mapL (K i) 1` and `|ψ⟩⟨ψ|` is `ψ.toState.op`, both by `rfl`.
  have key : LinearMap.trace ℂ (S.space ⊗[ℂ] R.space)
        ((TensorProduct.mapL (K i) (1 : R.space →L[ℂ] R.space)).toLinearMap
          ∘ₗ ψ.toState.op.toLinearMap)
      = LinearMap.trace ℂ S.space ((K i).toLinearMap ∘ₗ ψ.toState.reducedLeft.op.toLinearMap) := by
    rw [← hA]
    simpa only [TensorProduct.toLinearMap_mapL, ContinuousLinearMap.toLinearMap_one,
      Module.End.one_eq_id] using
      LinearMap.trace_tensorMap_id_comp_eq_trace_comp_partialTraceRight
        (stdOrthonormalBasis ℂ R.space) (K i).toLinearMap ψ.toState.op.toLinearMap
  exact key

/-- **Wilde Theorem 9.5.1**, at the Kraus family `channelOnLeft` selects:
`F_e(ρ, N) = Σ_m |Tr{ρ K^m}|²`, in the book's own spelling with `ρ` on the left.

Proved at an ARBITRARY purification `ψ`, with purification independence nowhere assumed — the reverse
of the book's order, which invokes independence first and then specialises to the canonical
purification. -/
theorem entanglementFidelityAt_eq_sum_normSq_trace (N : State S → State S) (hN : IsChannelTo N)
    (ψ : PureState (S ⊗ R)) :
    entanglementFidelityAt N hN ψ
      = ∑ i, ‖LinearMap.trace ℂ S.space
          ((ψ.toState.reducedLeft.op : S.space →L[ℂ] S.space).toLinearMap
            ∘ₗ (Classical.choose (Wilde.Core.Coding.exists_kraus_of_isChannelTo hN) i).toLinearMap)‖
              ^ 2 := by
  rw [entanglementFidelityAt_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_channelOnLeftKraus_eq_trace]
  congr 2
  -- `trace_comp_comm' f g : trace (g ∘ₗ f) = trace (f ∘ₗ g)`, so the arguments go ρ then K to turn
  -- `Tr{K ρ}` into the book's `Tr{ρ K}`.
  exact LinearMap.trace_comp_comm'
    ((ψ.toState.reducedLeft.op : S.space →L[ℂ] S.space).toLinearMap)
    ((Classical.choose (Wilde.Core.Coding.exists_kraus_of_isChannelTo hN) i).toLinearMap)

/-- **Purification independence, in FULL — including different reference systems.**

This is what Wilde asserts at `tex:2309–2333`. It falls out of Theorem 9.5.1 in three lines, because
the right-hand side `Σ_m |Tr{ρ K^m}|²` mentions neither the purification nor its reference system:
`ρ` is the reduced state and `K` depends only on the channel.

**Note the order.** Wilde proves independence FIRST and uses it to prove Theorem 9.5.1. Taking the
theorem directly at an arbitrary purification reverses that, and the reversal is what removes the
isometry argument entirely — no `R₁ → R₂` isometry is constructed here, and none is needed. -/
theorem entanglementFidelityAt_congr_of_reducedLeft_eq {R₁ R₂ : QSystem}
    (N : State S → State S) (hN : IsChannelTo N)
    (ψ : PureState (S ⊗ R₁)) (φ : PureState (S ⊗ R₂))
    (h : ψ.toState.reducedLeft = φ.toState.reducedLeft) :
    entanglementFidelityAt N hN ψ = entanglementFidelityAt N hN φ := by
  rw [entanglementFidelityAt_eq_sum_normSq_trace, entanglementFidelityAt_eq_sum_normSq_trace, h]

end Wilde.Ch09
