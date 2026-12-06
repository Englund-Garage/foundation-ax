/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import AxQM.Core.ConditionalEntropy
import QITFoundation.API.Entropy
import QITFoundation.R50.Wilde.Ch11.Theorem11_10_3

/-!
# Wilde Exercise 11.10.1 — AFW for the coherent information

`wilde-ch11-quantum-information-and-entropy.tex:2925–2933 (order)`:

> [AFW for Coherent Information] Prove that `|I(A⟩B)_ρ − I(A⟩B)_σ| ≤ 2ε log dim(H_A) + g₂(ε)`, with
> `½‖ρ_AB − σ_AB‖₁ ≤ ε ∈ [0, 1]`.

`I(A⟩B) = −H(A|B)` (`State.coherentInfoOfState_def`), so this is Theorem 11.10.3's general clause with the sign
flipped inside the absolute value — `exact`, in nats (`g2` = Wilde's `g₂` with the natural logarithm, the tree's
convention).

Ported from the Wilde formalization `Wilde/Ch11/Exercise11_10_1.lean` (Apache-2.0). The source's non-vacuity remark points at
Theorem 11.10.3's witness pair (`afw_witness`), which the R50 port of that module does not carry.
-/

namespace Wilde.Ch11

open AxQM

variable {A B : QSystem}

/-- **Wilde Exercise 11.10.1 (AFW for the coherent information)**: `I(A⟩B) = −H(A|B)`, so the same bound. -/
theorem abs_coherentInfo_sub_le_of_traceDistance_le (ρ σ : State (A ⊗ B)) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hT : ρ.traceDistance σ ≤ ε) :
    |ρ.coherentInfoOfState - σ.coherentInfoOfState| ≤ 2 * ε * Real.log A.dim + g2 ε := by
  have h := theorem11_10_3_condEntropy ρ σ hε hT
  simp only [State.coherentInfoOfState]
  rw [neg_sub_neg, abs_sub_comm]
  exact h

end Wilde.Ch11
