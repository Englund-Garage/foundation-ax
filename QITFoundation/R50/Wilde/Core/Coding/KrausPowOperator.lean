import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import AxQM.Postulates.API.TensorPowDim
import AxQM.Postulates.PiTensor
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.PiTensorProduct.InnerProduct

namespace Wilde.Core.Coding

open AxQM

variable {S : QSystem}

/-- Every tensor power of a nontrivial system is nontrivial: its dimension is positive. -/
theorem nontrivial_tensorPow_space [Nontrivial S.space] (m : ℕ) :
    Nontrivial ((S ^⊗ₛ m).space) := by
  apply Module.nontrivial_of_finrank_pos (R := ℂ)
  rw [QSystem.finrank_tensorPow_space]
  exact pow_pos Module.finrank_pos m

end Wilde.Core.Coding
