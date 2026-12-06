import QITFoundation.R50.Mathlib.Data.ENNReal.Basic
import AxQM.Postulates.API.Associator
import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import QITFoundation.R50.QA.Postulates.API.ReducedStateReshape
import AxQM.Postulates.API.ReferencePurification
import AxQM.Postulates.API.ReducedStateComm
import AxQM.Postulates.Composite
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.Mathlib.PartialTrace
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import AxQM.Postulates.API.SystemIsoComm
import QITFoundation.R50.QA.Postulates.Evolution
import QITFoundation.R50.QA.Postulates.SystemIso

/-!
# Reference purification on a copy of the input system

Transport the canonical model reference onto the original system using equal
finite dimensions. This gives the copy-reference shape used in Wilde,
Definition 13.5.1; purification is as in Nielsen & Chuang §2.5 and §12.4.1.
-/

namespace Wilde.Core

open AxQM

variable {S T : QSystem}

/-- Equal-dimensional systems are isomorphic via their standard orthonormal bases. -/
noncomputable def isoOfDimEq
    (h : Module.finrank ℂ S.space = Module.finrank ℂ T.space) : S ≃ₛ T :=
  ⟨(stdOrthonormalBasis ℂ S.space).equiv (stdOrthonormalBasis ℂ T.space) (finCongr h)⟩

/-- Rename the canonical Euclidean reference to a copy of the original system. -/
noncomputable def refIso (S : QSystem) :
    (QSystem.ofModel (EuclideanSpace ℂ (Fin S.dim))) ≃ₛ S :=
  isoOfDimEq finrank_euclideanSpace_fin

/-- Canonical reference purification transported to the copy-reference system. -/
noncomputable def refPurifyOn (ρ : State S) : PureState (S ⊗ S) :=
  (State.refPurify ρ).congr (QSystem.Iso.tmul (refIso S) (QSystem.Iso.refl S))

/-- Transporting only the reference preserves the system marginal. -/
theorem refPurifyOn_reducedRight (ρ : State S) :
    (refPurifyOn ρ).toState.reducedRight = ρ := by
  rw [refPurifyOn, PureState.congr_toState, State.reducedRight_congr_tmul_refl,
    State.refPurify_reducedRight]

end Wilde.Core
