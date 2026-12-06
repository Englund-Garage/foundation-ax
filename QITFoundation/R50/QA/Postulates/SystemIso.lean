import AxQM.Postulates.SystemIso
import AxQM.Postulates.Evolution
import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.Mathlib.DensityOperatorOps
import QITFoundation.Postulates.Measurement
import QITFoundation.Postulates.Observable
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction

/-!
# Transport along isomorphisms (re-export)

The declarations that lived here (`State.congr_op`, `PureState.congr_toState`) moved, with the same names and statements, into
`QITFoundation.Postulates.SystemIso`, which this module imports, so every R50 importer still sees them.
-/
