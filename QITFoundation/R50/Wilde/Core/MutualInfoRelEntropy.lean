/- Ported from the Apache-2.0 formalization of Wilde's text by the same author.
The support-restricted logarithm identity includes rank-deficient states. -/
import AxQM.Postulates.API.RelativeEntropy
import QITFoundation.Mathlib.Klein
import QITFoundation.API.Entropy
import QITFoundation.R50.Mathlib.Algebra.Group.Defs
import ToMathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import ToMathlib.Analysis.InnerProductSpace.PartialTraceAbstract
import QITFoundation.Mathlib.PartialTrace
import ToMathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ToMathlib.Analysis.InnerProductSpace.CFC
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy
import QITFoundation.Mathlib.QuantumRelativeEntropy
import QITFoundation.R50.Mathlib.Analysis.InnerProductSpace.TensorProduct
import ToMathlib.Analysis.InnerProductSpace.TensorProduct
import AxQM.Postulates.Composite
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import AxQM.Postulates.PartialTrace
import AxQM.Postulates.PartialTraceTensor
import QITFoundation.R50.Wilde.Core.SupportLogAdditivity

namespace Wilde.Core
open AxQM ContinuousLinearMap
open scoped TensorProduct
variable {A B : QSystem}

/-- Mutual information is the relative entropy to the product of the marginals,
with no faithfulness hypothesis (Wilde, Chapter 11). -/
theorem quantumRelativeEntropy_tmul_reduced (ρ : State (A ⊗ B)) :
    ρ.quantumRelativeEntropy (ρ.reducedLeft.tmul ρ.reducedRight) = ρ.vonNeumannMutualInfo := by
  have hA : LinearMap.partialTraceRight (stdOrthonormalBasis ℂ B.space) ρ.op.toLinearMap
      = ρ.reducedLeft.op.toLinearMap := by
    rw [State.reducedLeft_op, LinearMap.coe_toContinuousLinearMap]
  have hB : LinearMap.partialTraceLeft (stdOrthonormalBasis ℂ A.space) ρ.op.toLinearMap
      = ρ.reducedRight.op.toLinearMap := by
    rw [State.reducedRight_op, LinearMap.coe_toContinuousLinearMap]
  have hsplit := cfc_log_tmul_reduced_comp_op ρ
  have hcomp : (cfc Real.log (ρ.reducedLeft ⊗ ρ.reducedRight).op).toLinearMap ∘ₗ ρ.op.toLinearMap
      = (TensorProduct.mapL (cfc Real.log ρ.reducedLeft.op) (1 : B.space →L[ℂ] B.space)
          + TensorProduct.mapL (1 : A.space →L[ℂ] A.space)
              (cfc Real.log ρ.reducedRight.op)).toLinearMap ∘ₗ ρ.op.toLinearMap := by
    exact congrArg ContinuousLinearMap.toLinearMap hsplit
  have htr := congrArg (LinearMap.trace ℂ (A.compose B).space) hcomp
  have ht1' : LinearMap.trace ℂ (A.space ⊗[ℂ] B.space)
        ((TensorProduct.mapL (cfc Real.log ρ.reducedLeft.op)
            (1 : B.space →L[ℂ] B.space)).toLinearMap ∘ₗ ρ.op.toLinearMap)
      = LinearMap.trace ℂ A.space
        ((cfc Real.log ρ.reducedLeft.op).toLinearMap ∘ₗ ρ.reducedLeft.op.toLinearMap) := by
    rw [← hA]
    simpa only [TensorProduct.toLinearMap_mapL, ContinuousLinearMap.toLinearMap_one,
      Module.End.one_eq_id] using
      LinearMap.trace_tensorMap_id_comp_eq_trace_comp_partialTraceRight
        (stdOrthonormalBasis ℂ B.space) (cfc Real.log ρ.reducedLeft.op).toLinearMap
        ρ.op.toLinearMap
  have ht2' : LinearMap.trace ℂ (A.space ⊗[ℂ] B.space)
        ((TensorProduct.mapL (1 : A.space →L[ℂ] A.space)
            (cfc Real.log ρ.reducedRight.op)).toLinearMap ∘ₗ ρ.op.toLinearMap)
      = LinearMap.trace ℂ B.space
        ((cfc Real.log ρ.reducedRight.op).toLinearMap ∘ₗ ρ.reducedRight.op.toLinearMap) := by
    rw [← hB]
    simpa only [TensorProduct.toLinearMap_mapL, ContinuousLinearMap.toLinearMap_one,
      Module.End.one_eq_id] using
      LinearMap.trace_tensorMap_id_comp_eq_trace_comp_partialTraceLeft
        (stdOrthonormalBasis ℂ A.space) (cfc Real.log ρ.reducedRight.op).toLinearMap
        ρ.op.toLinearMap
  have hmapadd := map_add (LinearMap.trace ℂ (A.compose B).space)
      ((TensorProduct.mapL (cfc Real.log ρ.reducedLeft.op)
          (1 : B.space →L[ℂ] B.space)).toLinearMap ∘ₗ ρ.op.toLinearMap)
      ((TensorProduct.mapL (1 : A.space →L[ℂ] A.space)
          (cfc Real.log ρ.reducedRight.op)).toLinearMap ∘ₗ ρ.op.toLinearMap)
  have htr2 : LinearMap.trace ℂ (A.compose B).space
        ((cfc Real.log (ρ.reducedLeft ⊗ ρ.reducedRight).op).toLinearMap ∘ₗ ρ.op.toLinearMap)
      = LinearMap.trace ℂ A.space
          ((cfc Real.log ρ.reducedLeft.op).toLinearMap ∘ₗ ρ.reducedLeft.op.toLinearMap)
        + LinearMap.trace ℂ B.space
          ((cfc Real.log ρ.reducedRight.op).toLinearMap ∘ₗ ρ.reducedRight.op.toLinearMap) :=
    htr.trans (hmapadd.trans (congrArg₂ (· + ·) ht1' ht2'))
  rw [State.quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub,
    State.vonNeumannMutualInfo_def, htr2, map_add RCLike.re,
    ρ.reducedLeft.isDensity.re_trace_cfc_log_self_eq_neg_vonNeumannEntropy,
    ρ.reducedRight.isDensity.re_trace_cfc_log_self_eq_neg_vonNeumannEntropy]
  simp only [State.vonNeumannEntropy]
  ring
end Wilde.Core
