import AxQM.Postulates.PartialTrace
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTraceTensor
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.QA.Postulates.StateSpace
import QITFoundation.API.Entropy
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import AxQM.Postulates.API.PureMarginalEntropy

/-!
# Pure marginal entropy

The coefficient matrix of a pure vector gives the two marginal matrices
`C C†` and `(C† C)ᵀ`. Sylvester's characteristic-polynomial identity shows
that their eigenvalue multisets agree after adjoining zeros. Those zeros
contribute nothing to entropy. This is the spectral content of the Schmidt
argument in Nielsen and Chuang, Theorem 11.8(3).
-/

open scoped InnerProductSpace TensorProduct
open Polynomial
noncomputable section
namespace AxQM

namespace R50Aux

/-- Zero padding of characteristic polynomials does not change spectral entropy. -/
private theorem entropy_eq_of_charpoly_padding {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (A : E →ₗ[ℂ] E) (B : F →ₗ[ℂ] F)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (h : X ^ Module.finrank ℂ F * A.charpoly = X ^ Module.finrank ℂ E * B.charpoly) :
    A.vonNeumannEntropy = B.vonNeumannEntropy := by
  have hr := congrArg (fun p : ℂ[X] => (p.roots.map (fun z => Real.negMulLog z.re)).sum) h
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) A.charpoly_monic.ne_zero),
      roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) B.charpoly_monic.ne_zero),
      roots_X_pow, roots_X_pow,
      hA.roots_charpoly_eq_eigenvalues rfl,
      hB.roots_charpoly_eq_eigenvalues rfl] at hr
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
    Multiset.map_singleton, Complex.zero_re, Real.negMulLog_zero,
    Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero, zero_add,
    Multiset.map_map, Function.comp_def] at hr
  rw [LinearMap.vonNeumannEntropy_of_isSymmetric hA,
    LinearMap.vonNeumannEntropy_of_isSymmetric hB, Real.entropy_eq, Real.entropy_eq]
  exact hr

end R50Aux

end AxQM
