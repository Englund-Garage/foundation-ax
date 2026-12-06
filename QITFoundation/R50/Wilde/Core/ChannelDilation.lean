/-
Copyright (c) 2026 Dirk Englund and contributors.
Released under MIT license as described in the file LICENSE.
-/
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.Wilde.Ch11.Theorem11_8_1

namespace Wilde.Core

open ContinuousLinearMap

/-- The support condition survives conjugation by an isometry. -/
theorem hasSupportLE_conj_isometry {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]
    {V : E →L[ℂ] F} (hV : adjoint V ∘L V = 1) {ρ σ : E →L[ℂ] E}
    (h : ContinuousLinearMap.HasSupportLE ρ σ) :
    ContinuousLinearMap.HasSupportLE (V ∘L ρ ∘L adjoint V) (V ∘L σ ∘L adjoint V) :=
  Wilde.Ch11.hasSupportLE_conj_isometry hV h

end Wilde.Core
