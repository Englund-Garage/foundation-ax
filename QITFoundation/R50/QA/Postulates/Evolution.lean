import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction

/-!
# Evolution API (re-export)

The declarations that lived here (`Evolution.adjoint_comp_self`, `id_op`, `id_comp`, `evolve_op`, `evolve_comp`) moved, with the same names and statements, into
`QITFoundation.Postulates.Evolution`, which this module imports, so every R50 importer still sees them.
-/
