import QITFoundation.Native.NC
import AxQM.NC.Ch2.Exercise2_74
import AxQM.NC.Ch2.Exercise2_78
import AxQM.NC.Ch2.Problem2_2
import AxQM.NC.Ch2.Exercise2_81
import AxQM.NC.Ch9.Theorem9_3
import AxQM.NC.Ch9.Theorem9_4
import AxQM.NC.Ch11.Theorem11_8
import AxQM.NC.Ch11.Theorem11_6
import AxQM.NC.Ch11.Theorem11_10
import AxQM.NC.Ch11.StrongSubadditivityGeneral
import AxQM.NC.Ch11.Subadditivity
import AxQM.NC.Ch11.TriangleInequality
import AxQM.NC.Ch11.Theorem11_15
import AxQM.NC.Ch11.Exercise11_25
import AxQM.NC.Ch12.Problem12_1
import AxQM.NC.Ch12.CoherentInformation
import AxQM.NC.Ch12.Exercise12_15
open Lean Elab Command
def lvStr (l : List Name) : String := String.intercalate "," (l.map Name.toString)
def kindStr : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | _ => "other"
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut ns : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if (`QITFoundation.Native.NC).isPrefixOf m && !n.isInternal then ns := ns.push n
  for n in ns.qsort (·.toString < ·.toString) do
    let rel := n.replacePrefix `QITFoundation.Native .anonymous
    let ax := `AxQM ++ rel
    let ci := (env.find? n).get!
    let mut te := false
    let mut ve := false
    if env.contains ax then
      let r ← liftTermElabM do
        let x ← Lean.Meta.mkConstWithFreshMVarLevels n
        let y ← Lean.Meta.mkConstWithFreshMVarLevels ax
        let tx ← Lean.Meta.inferType x
        let ty ← Lean.Meta.inferType y
        pure (← Lean.Meta.isDefEq tx ty, ← Lean.Meta.isDefEq x y)
      te := r.1; ve := r.2
    let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    IO.println s!"LEVELS|{rel}|{lvStr ci.levelParams}|{env.contains ax}|{kindStr ci}|type_eq={te}|value_eq={ve}|{m}"
