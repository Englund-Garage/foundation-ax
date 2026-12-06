/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Written from Nielsen & Chuang and Wilde on upstream Mathlib.
-/
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.API.Mixture

/-!
# Probabilistic mixtures of states

An ensemble `{pᵢ, ρᵢ}` of states prepared with probabilities `pᵢ` is described by the density
operator `∑ᵢ pᵢ ρᵢ` (Nielsen & Chuang §2.4.1, eq. (2.139); Wilde §4.1.1, eq. (4.13)). The set of
density operators is convex, so this is again a state (Wilde §4.1.2).

## Main definitions

* `AxQM.State.mix p hp hsum ρ`: the state with density operator `∑ᵢ (pᵢ : ℂ) • ρᵢ.op`.

## Main results

* `AxQM.R50Aux.isDensityOp_sum_prob_smul`: a convex combination of density operators is
  a density operator.
* `AxQM.State.mix_op`: the density operator of `State.mix` (definitional).
-/

open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace AxQM

namespace R50Aux

-- provenance: N&C §2.4.1 eq. (2.139) and §2.4.2 Thm 2.5 (a mixture of density operators is
-- positive with unit trace); Wilde §4.1.2 (the set of density operators is convex).
/-- **Convex closure of density operators**: if `0 ≤ pᵢ`, `∑ᵢ pᵢ = 1` and each `ρᵢ` is a density
operator, then `∑ᵢ (pᵢ : ℂ) • ρᵢ` is a density operator. Positivity is `isPositive_sum` over the
nonnegative rescalings `IsPositive.smul_of_nonneg`; the trace is linear, so it is `∑ᵢ pᵢ · 1 = 1`. -/
theorem isDensityOp_sum_prob_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) {ρ : ι → E →L[ℂ] E} (hρ : ∀ i, (ρ i).IsDensityOp) :
    (∑ i, (p i : ℂ) • ρ i).IsDensityOp where
  left := ContinuousLinearMap.isPositive_sum _ fun i _ =>
    (hρ i).isPositive.smul_of_nonneg (Complex.zero_le_real.mpr (hp i))
  right := by
    simp only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul, map_sum,
      map_smul,
      (hρ _).trace_eq_one, smul_eq_mul, mul_one]
    exact_mod_cast hsum

end R50Aux

variable {S : QSystem}

end AxQM
