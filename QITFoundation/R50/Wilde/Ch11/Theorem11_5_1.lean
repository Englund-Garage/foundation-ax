/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.Core
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.NC.Ch11.TriangleInequality
import QITFoundation.R50.QA.NC.Ch11.Exercise11_25
import AxQM.Postulates.API.Ensemble
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.Eigenbasis
import QITFoundation.R50.QA.Postulates.API.PureMarginalEntropy
import AxQM.Postulates.API.ReducedStateComm
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.SystemIsoComm
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso
import QITFoundation.R50.Wilde.Ch11.CondEntropy

/-!
# Wilde Theorem 11.5.1 — the conditional entropy is bounded by `log dim H_A`

> Let `ρ_AB ∈ D(H_A ⊗ H_B)`. The following bound applies to the absolute value of the
> conditional entropy `H(A|B)_ρ`: `|H(A|B)_ρ| ≤ log dim(H_A)`. The bounds are saturated for
> `ρ_AB = π_A ⊗ σ_B`, where `π_A` is the maximally mixed state and `σ_B ∈ D(H_B)`, and for
> `ρ_AB = Φ_AB` (the maximally entangled state).

This module ports the bound, `abs_condEntropy_le_log_dim`. The saturation claims of the source
file are outside this module's work set and are not ported here.

The two halves of the bound come from opposite sides of the corpus: the upper is Wilde's own
argument (Theorem 11.4.1, then maximum entropy), the lower is the Araki–Lieb triangle
inequality. Note which face of Araki–Lieb: because conditioning is on the RIGHT factor it is
the `reducedRight − reducedLeft` face, not its mirror — transposing them is invisible on every
state with `H(A) = H(B)`.

Nats throughout. `QSystem.dim` is `Module.finrank ℂ S.space` by definition; the statement uses
the carrier-blind spelling and the proof opens by unfolding it.
-/

namespace Wilde.Ch11

open AxQM

/-- **Wilde Theorem 11.5.1**, the bound: `|H(A|B)_ρ| ≤ log dim(H_A)`. Upper half from
`Wilde.Ch11.CondEntropy.condEntropy_le_reducedLeft` (Theorem 11.4.1) and
`State.vonNeumannEntropy_le_log_finrank`; lower half from the Araki–Lieb triangle inequality
`State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le`, which rearranges to
`H(A|B) ≥ −H(A) ≥ −log dim H_A`. -/
theorem abs_condEntropy_le_log_dim {A B : QSystem} (ρ : State (A ⊗ B)) :
    |ρ.condVonNeumannEntropy| ≤ Real.log (A.dim) := by
  simp only [QSystem.dim]
  have hmax := State.vonNeumannEntropy_le_log_finrank ρ.reducedLeft
  have hcond := Wilde.Ch11.CondEntropy.condEntropy_le_reducedLeft ρ
  have htri := State.vonNeumannEntropy_reducedRight_sub_reducedLeft_le ρ
  rw [abs_le, State.condVonNeumannEntropy_def]
  refine ⟨by linarith, ?_⟩
  rw [← State.condVonNeumannEntropy_def]; linarith

end Wilde.Ch11
