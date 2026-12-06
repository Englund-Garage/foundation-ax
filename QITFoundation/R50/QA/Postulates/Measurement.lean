import QITFoundation.Postulates.Measurement
import QITFoundation.R50.Mathlib.Topology.Algebra.UniformMulAction
import QITFoundation.R50.QA.Postulates.StateSpace

/-!
# Measurement API (re-export)

The declarations that lived here (`Measurement.ofOrthonormalBasis_op`, `bornProb_nonneg`, `sum_bornProb_eq_one`, `bornProb_eq_re_trace_postOp`, `postMeasurement_op`) moved, with the same names and statements, into
`QITFoundation.Postulates.Measurement`, which this module imports, so every R50 importer still sees them.
-/
