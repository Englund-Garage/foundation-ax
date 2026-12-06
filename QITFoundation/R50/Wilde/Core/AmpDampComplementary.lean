/-
The complementary channel of the real amplitude-damping circuit is amplitude damping
at the complementary parameter. Ported from the Apache-2.0 formalization of Wilde's text by the same author.
Reference: Wilde & Khatri, exer-AD_complement; Nielsen & Chuang, eq. 8.108.
-/
import QITFoundation.R50.Wilde.Core.PartialTraceLeftOperatorSum
import QITFoundation.R50.QA.Concrete.AmplitudeDampingCircuit

open scoped TensorProduct

namespace Wilde.Core

open AxQM.Concrete _root_.LinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] (b : OrthonormalBasis (Fin 2) ℂ H)

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The zero operation element of the complement is amplitude damping's zero element
at `cos²(θ/2)`. -/
theorem krausOpLeft_ampDampCircuitDilation_zero (θ : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Wilde.Core.LinearMap.krausOpLeft b (ampDampCircuitDilation b θ) 0
      = ampDampKrausZero b (Real.cos (θ / 2) ^ 2) := by
  have hsin : (0 : ℝ) ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsqrt : (Real.sqrt (1 - Real.cos (θ / 2) ^ 2) : ℂ) = (Real.sin (θ / 2) : ℂ) := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin]
  have hrestrict (k : Fin 2) (y z : H) :
      LinearMap.restrictLeft b k (y ⊗ₜ[ℂ] z) = (inner ℂ (b k) y) • z := by
    simp [LinearMap.restrictLeft]
  ext x
  rw [Wilde.Core.LinearMap.krausOpLeft_apply, ampDampCircuitDilation, LinearMap.comp_apply,
    LinearMap.embedRight_apply, ampDampCircuit_apply_tmul_zero]
  simp only [map_add, map_smul, hrestrict, b.inner_eq_ite, ampDampKrausZero,
    hsqrt, LinearMap.add_apply, LinearMap.smul_apply, qubitProj_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq]
  module

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- The one operation element of the complement is amplitude damping's one element
at `cos²(θ/2)`. -/
theorem krausOpLeft_ampDampCircuitDilation_one (θ : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Wilde.Core.LinearMap.krausOpLeft b (ampDampCircuitDilation b θ) 1
      = ampDampKrausOne b (Real.cos (θ / 2) ^ 2) := by
  have hcos : (0 : ℝ) ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have hsqrt : (Real.sqrt (Real.cos (θ / 2) ^ 2) : ℂ) = (Real.cos (θ / 2) : ℂ) := by
    rw [Real.sqrt_sq hcos]
  have hrestrict (k : Fin 2) (y z : H) :
      LinearMap.restrictLeft b k (y ⊗ₜ[ℂ] z) = (inner ℂ (b k) y) • z := by
    simp [LinearMap.restrictLeft]
  ext x
  rw [Wilde.Core.LinearMap.krausOpLeft_apply, ampDampCircuitDilation, LinearMap.comp_apply,
    LinearMap.embedRight_apply, ampDampCircuit_apply_tmul_zero]
  simp only [map_add, map_smul, hrestrict, b.inner_eq_ite, ampDampKrausOne,
    hsqrt, LinearMap.smul_apply, AxQM.Concrete.R50Aux.qubitLower_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  module

omit [CompleteSpace H] in
/-- Tracing out the system of the real circuit gives amplitude damping at the
complementary parameter, with no phase or unitary correction. -/
theorem partialTraceLeft_ampDampCircuitDilation_conj (θ : ℝ) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (ρ : H →ₗ[ℂ] H) :
    partialTraceLeft b
        (ampDampCircuitDilation b θ ∘ₗ ρ ∘ₗ adjoint (ampDampCircuitDilation b θ))
      = ampDampChannel b (Real.cos (θ / 2) ^ 2) ρ := by
  rw [Wilde.Core.LinearMap.partialTraceLeft_conj_eq_sum_krausOpLeft, Fin.sum_univ_two,
    krausOpLeft_ampDampCircuitDilation_zero b θ hθ0 hθπ,
    krausOpLeft_ampDampCircuitDilation_one b θ hθ0 hθπ, ampDampChannel]

end Wilde.Core
