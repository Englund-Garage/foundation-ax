import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Concrete.QubitBasisOperators
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import AxQM.Concrete.AmplitudeDampingChannel

-- ctx7-exempt: every Mathlib name used here was checked by grep against the pinned upstream source
-- in .lake/packages/mathlib (lane rule 6); the ctx7 CLI needs approval in this non-interactive lane.

/-!
# The amplitude-damping channel (Nielsen & Chuang §8.3.5)

The qubit amplitude-damping channel with damping parameter `γ`, presented by its two operation
elements on a qubit Hilbert space `H` with computational orthonormal basis `b : Fin 2 → H`:

* `E₀ = |0⟩⟨0| + √(1-γ) |1⟩⟨1| = diag(1, √(1-γ))` (`ampDampKrausZero`),
* `E₁ = √γ |0⟩⟨1| = √γ σ₋` (`ampDampKrausOne`),

and the channel `E_AD(ρ) = E₀ ρ E₀† + E₁ ρ E₁†` (`ampDampChannel`, N&C eq. 8.107). We record the
action of the operation elements on the basis, the self-adjointness of `E₀`, and the completeness
relation `E₀† E₀ + E₁† E₁ = I` for `0 ≤ γ ≤ 1` (trace preservation).

All proofs reduce to the two basis vectors: linear maps agree when they agree on `b 0`, `b 1`
(`Basis.ext`), and vectors agree when their inner products against `b 0`, `b 1` agree
(`ext_inner_left_basis`).
-/

open scoped InnerProductSpace

noncomputable section

namespace AxQM.Concrete

-- One binder block in the original order, so that every declaration carries its instance binders
-- in the the original's order (`[FiniteDimensional ℂ H] [CompleteSpace H]` before `b`); the basis-action
-- lemmas, which hold without them, `omit` the two finite-dimensionality binders.
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] (b : OrthonormalBasis (Fin 2) ℂ H)

namespace R50Aux

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- `σ₋ v = ⟨1|v⟩ |0⟩`: the lowering operator applied to a vector. -/
theorem qubitLower_apply (v : H) : qubitLower b v = (inner ℂ (b 1) v) • b 0 :=
  InnerProductSpace.rankOne_apply (b 0) (b 1) v

end R50Aux

end AxQM.Concrete
