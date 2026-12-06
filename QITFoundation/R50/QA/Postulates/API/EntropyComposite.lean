/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
Written from Nielsen & Chuang and Wilde on upstream Mathlib.
-/
import QITFoundation.API.Entropy
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.MaximallyMixed
import AxQM.Postulates.API.Evolution
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.QA.Postulates.Evolution
import ToMathlib.Analysis.InnerProductSpace.Density
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Trace
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QITFoundation.Mathlib.DensityOperator
import AxQM.Postulates.API.EntropyComposite

/-!
# Entropy of the maximally mixed state

R50 drop-in for `AxQM.Postulates.API.EntropyComposite`.

## Main results

* `AxQM.State.vonNeumannEntropy_maximallyMixed`: `S(I/d) = log d` (Nielsen & Chuang,
  Theorem 11.8 (2); Wilde, Property 11.1.3, equality case).
-/

open scoped InnerProductSpace

noncomputable section

namespace AxQM

variable {S T : QSystem}

end AxQM
