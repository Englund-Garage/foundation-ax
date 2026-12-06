/- Port of the supplied upstream-Wilde Apache-2.0 source (qoptics C1, 2026-10-22); Wilde §21.6 / N&C §8.3.5
(amplitude damping, operation elements `E₀ = diag(1, √(1-γ))`, `E₁ = √γ |0⟩⟨1|`). -/
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import QITFoundation.R50.QA.Concrete.AmplitudeDampingChannel
import AxQM.Postulates.API.Qubit
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import QITFoundation.R50.Wilde.Ch21.AmplitudeDampingChannel
import QITFoundation.R50.Wilde.Ch24.AmpDampAntidegradable

/-!
# Amplitude damping in the computational basis (qoptics C1, 2026-10-22)

`mat f` is the matrix of a qubit operator in `Wilde.Ch21.qb`. We prove that the matrix of
`Wilde.Ch21.ampDampState γ ρ` is `adMat γ (mat ρ)` with the Kraus pair `K₀ = diag(1, √(1−γ))`,
`K₁ = √γ |0⟩⟨1|`, that states are determined by their matrices, and the composition law
`AD_a ∘ AD_b = AD_{1−(1−a)(1−b)}` (two lossy beam splitters in series multiply transmissivities).
-/

open AxQM AxQM.Concrete Wilde.Ch21 Matrix

namespace Wilde.Applications.QOptics
noncomputable section

/-- `K₀ = diag(1, √(1−γ))`. -/
def adK0 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)]
/-- `K₁ = √γ |0⟩⟨1|`. -/
def adK1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, (Real.sqrt γ : ℂ); 0, 0]

/-- Amplitude damping at the matrix tier. -/
def adMat (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  adK0 γ * ρ * (adK0 γ)ᴴ + adK1 γ * ρ * (adK1 γ)ᴴ

/-- Matrix of a qubit operator in the computational basis `qb`. -/
abbrev mat (f : qubit.space →ₗ[ℂ] qubit.space) : Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toMatrix qb.toBasis qb.toBasis f

-- `qb` is kept abstract so the basis-action simp lemmas of `ampDampKrausZero`/`ampDampKrausOne`
-- fire; `Complex.coe_smul` is excluded so `↑√γ • v` stays a `ℂ`-smul that `map_smul` moves past `qb.repr`.
theorem mat_ampDampKrausZero (γ : ℝ) : mat (ampDampKrausZero qb γ) = adK0 γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, LinearMap.toMatrix_apply, adK0, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_self, map_smul,
      -Complex.coe_smul]

theorem mat_ampDampKrausOne (γ : ℝ) : mat (ampDampKrausOne qb γ) = adK1 γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, LinearMap.toMatrix_apply, adK1, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_self, map_smul,
      -Complex.coe_smul]

theorem mat_ampDampChannel (γ : ℝ) (X : qubit.space →ₗ[ℂ] qubit.space) :
    mat (ampDampChannel qb γ X) = adMat γ (mat X) := by
  simp only [mat, ampDampChannel, map_add,
    LinearMap.toMatrix_comp qb.toBasis qb.toBasis qb.toBasis, LinearMap.toMatrix_adjoint qb qb]
  have h0 := mat_ampDampKrausZero γ
  have h1 := mat_ampDampKrausOne γ
  simp only [mat] at h0 h1
  rw [h0, h1]
  simp only [adMat, Matrix.mul_assoc]

/-- **Bridge to the State tier**: the matrix of `ampDampState γ ρ` is `adMat γ` of the matrix of `ρ`. -/
theorem mat_ampDampState (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ρ : State qubit) :
    mat ((ampDampState γ h0 h1 ρ).op : qubit.space →ₗ[ℂ] qubit.space)
      = adMat γ (mat (ρ.op : qubit.space →ₗ[ℂ] qubit.space)) := by
  have h : ((ampDampState γ h0 h1 ρ).op : qubit.space →ₗ[ℂ] qubit.space)
      = ampDampChannel qb γ (ρ.op : qubit.space →ₗ[ℂ] qubit.space) :=
    Wilde.Ch24.coe_krausSumₗ_adKraus γ ρ.op
  rw [h, mat_ampDampChannel]

/-- Qubit states are determined by their matrices. -/
theorem state_ext_mat {σ τ : State qubit}
    (h : mat (σ.op : qubit.space →ₗ[ℂ] qubit.space) = mat (τ.op : qubit.space →ₗ[ℂ] qubit.space)) :
    σ = τ := by
  apply State.ext
  apply ContinuousLinearMap.coe_injective
  exact (LinearMap.toMatrix qb.toBasis qb.toBasis).injective h

/-- Matrix-tier composition law. -/
theorem adMat_comp (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adMat a (adMat b X) = adMat (1 - (1 - a) * (1 - b)) X := by
  have e1 : (1 : ℝ) - (1 - (1 - a) * (1 - b)) = (1 - a) * (1 - b) := by ring
  have sa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0
  have sb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb0
  have sa' : Real.sqrt (1 - a) * Real.sqrt (1 - a) = 1 - a := Real.mul_self_sqrt (by linarith)
  have sb' : Real.sqrt (1 - b) * Real.sqrt (1 - b) = 1 - b := Real.mul_self_sqrt (by linarith)
  have hc : 0 ≤ 1 - (1 - a) * (1 - b) := by nlinarith
  have sc : Real.sqrt (1 - (1 - a) * (1 - b)) * Real.sqrt (1 - (1 - a) * (1 - b))
      = 1 - (1 - a) * (1 - b) := Real.mul_self_sqrt hc
  have sprod : Real.sqrt ((1 - a) * (1 - b)) = Real.sqrt (1 - a) * Real.sqrt (1 - b) :=
    Real.sqrt_mul (by linarith) _
  have cA : ((Real.sqrt a : ℂ)) * (Real.sqrt a : ℂ) = a := by exact_mod_cast sa
  have cB : ((Real.sqrt b : ℂ)) * (Real.sqrt b : ℂ) = b := by exact_mod_cast sb
  have cB' : ((Real.sqrt (1 - b) : ℂ)) * (Real.sqrt (1 - b) : ℂ) = 1 - b := by exact_mod_cast sb'
  have cC : ((Real.sqrt (1 - (1 - a) * (1 - b)) : ℂ)) * (Real.sqrt (1 - (1 - a) * (1 - b)) : ℂ)
      = 1 - (1 - a) * (1 - b) := by exact_mod_cast sc
  ext i j
  simp only [adMat, adK0, adK1, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, e1, sprod]
  fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal] <;>
    first
    | ring1
    | linear_combination (X 1 1) * (cB + ((Real.sqrt (1 - b) : ℂ)) * (Real.sqrt (1 - b) : ℂ) * cA
        + (a : ℂ) * cB' - cC)

/-- **Beam splitters in series multiply transmissivities**: `AD_a ∘ AD_b = AD_{1 − (1−a)(1−b)}`. -/
theorem ampDampState_comp (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ 1 - (1 - a) * (1 - b)) (hc1 : 1 - (1 - a) * (1 - b) ≤ 1) (ρ : State qubit) :
    ampDampState a ha0 ha1 (ampDampState b hb0 hb1 ρ)
      = ampDampState (1 - (1 - a) * (1 - b)) hc0 hc1 ρ := by
  apply state_ext_mat
  rw [mat_ampDampState, mat_ampDampState, mat_ampDampState, adMat_comp a b ha0 ha1 hb0 hb1]

end
end Wilde.Applications.QOptics
