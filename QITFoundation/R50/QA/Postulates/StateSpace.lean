import AxQM.Postulates.StateSpace
import QITFoundation.Postulates.QSystem
import QITFoundation.Mathlib.DensityOperator
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction

/-!
# State-space API (re-export)

The declarations that lived here (`State.isPositive_op`, `State.nontrivial_space`, `PureState.toState_op`) moved, with the same names and statements, into
`QITFoundation.Postulates.StateSpace`, which this module imports, so every R50 importer still sees them.
-/
