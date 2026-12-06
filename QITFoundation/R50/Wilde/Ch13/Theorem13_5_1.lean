import QITFoundation.R50.Wilde.Ch13.Exercise13_5_3
import QITFoundation.R50.Wilde.Ch13.Exercise13_5_4

/-! # Wilde Theorem 13.5.1
Additivity of coherent information for degradable quantum channels.
Ported from the Apache-2.0 formalization of Wilde's text by the same author; Wilde, second edition, §13.5.
The lower bound holds for arbitrary channels; degradability enters only in the upper bound.
-/

namespace Wilde.Ch13

open AxQM

variable {A B : QSystem}

/-- Superadditivity of coherent information, without a degradability hypothesis. -/
theorem theorem13_5_1_ge [Nonempty (PureState (A ⊗ A))] [Nonempty (PureState (B ⊗ B))]
    {N : State A → State A} {M : State B → State B}
    {NA : State (A ⊗ A) → State (A ⊗ A)} (hNA : IsTensorChannel id N NA)
    {MB : State (B ⊗ B) → State (B ⊗ B)} (hMB : IsTensorChannel id M MB)
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNM : IsTensorChannel N M NM)
    {NMR : State ((A ⊗ B) ⊗ (A ⊗ B)) → State ((A ⊗ B) ⊗ (A ⊗ B))}
    (hNMR : IsTensorChannel id NM NMR) :
    channelCoherentInfo NA + channelCoherentInfo MB ≤ channelCoherentInfo NMR :=
  exercise13_5_3 hNA hMB hNM hNMR

section Degradable

universe u

variable {A B : QSystem.{u}}

/-- Subadditivity of coherent information for degradable channels. -/
theorem theorem13_5_1_le [Nonempty (PureState ((A ⊗ B) ⊗ (A ⊗ B)))]
    {N : State A → State A} (hN : IsChannel N) (hNd : IsDegradable N)
    {M : State B → State B} (hM : IsChannel M) (hMd : IsDegradable M)
    {NA : State (A ⊗ A) → State (A ⊗ A)} (hNA : IsTensorChannel id N NA)
    {MB : State (B ⊗ B) → State (B ⊗ B)} (hMB : IsTensorChannel id M MB)
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNM : IsTensorChannel N M NM)
    {NMR : State ((A ⊗ B) ⊗ (A ⊗ B)) → State ((A ⊗ B) ⊗ (A ⊗ B))}
    (hNMR : IsTensorChannel id NM NMR) :
    channelCoherentInfo NMR ≤ channelCoherentInfo NA + channelCoherentInfo MB :=
  exercise13_5_4 hN hNd hM hMd hNA hMB hNM hNMR

/-- Wilde Theorem 13.5.1: coherent information is additive for degradable channels. -/
theorem theorem13_5_1 [Nonempty (PureState (A ⊗ A))] [Nonempty (PureState (B ⊗ B))]
    [Nonempty (PureState ((A ⊗ B) ⊗ (A ⊗ B)))]
    {N : State A → State A} (hN : IsChannel N) (hNd : IsDegradable N)
    {M : State B → State B} (hM : IsChannel M) (hMd : IsDegradable M)
    {NA : State (A ⊗ A) → State (A ⊗ A)} (hNA : IsTensorChannel id N NA)
    {MB : State (B ⊗ B) → State (B ⊗ B)} (hMB : IsTensorChannel id M MB)
    {NM : State (A ⊗ B) → State (A ⊗ B)} (hNM : IsTensorChannel N M NM)
    {NMR : State ((A ⊗ B) ⊗ (A ⊗ B)) → State ((A ⊗ B) ⊗ (A ⊗ B))}
    (hNMR : IsTensorChannel id NM NMR) :
    channelCoherentInfo NMR = channelCoherentInfo NA + channelCoherentInfo MB :=
  le_antisymm (theorem13_5_1_le hN hNd hM hMd hNA hMB hNM hNMR)
    (theorem13_5_1_ge hNA hMB hNM hNMR)

end Degradable

end Wilde.Ch13
