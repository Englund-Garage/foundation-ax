import QITFoundation.R50.QA.NC.Ch12.Problem12_1

namespace Wilde.Core

open AxQM

universe u v

variable {A : QSystem.{u}} {E : QSystem.{v}}

/-- `Nc` is complementary to `N` when a single unitary dilation with a pure
environment yields `N` on the system and `Nc` on the environment
(Wilde, Definition 13.5.2). The two systems may live in independent universes. -/
def IsComplementary (N : State A → State A) (Nc : State A → State E) : Prop :=
  ∃ (U : Evolution (A ⊗ E)) (ω : PureState E),
    (∀ ρ : State A, ρ.dilatedChannel U ω = N ρ) ∧
    ∀ ρ : State A, (U.evolve (ρ ⊗ ω.toState)).reducedRight = Nc ρ

end Wilde.Core
