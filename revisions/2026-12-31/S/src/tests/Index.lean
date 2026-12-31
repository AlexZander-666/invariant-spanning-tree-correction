import Lean
import Join
import AdamDomain
import Target
import Pair
import Twins
import Leaves
import Transport
import Blocks
import Spine
import Forest
import Upper
import Lower
import Compare
import Cut
import Bridge
import Spectrum
import Complement
import ComplementBridge
import Build
import Colour
import Orbit
import Cayley
import CauchyGram
import SignedIncidence
import IncidenceMinors
import MinorConnected
import MatrixTree
import Assembly
import Encoding
import PlaneRep
import ComponentBound
import TargetSemantics
import SpectrumLower
import InvariantTrees
import CostCheck
import G29Coefficient
import G29Words
import G29Diameter
import G29Energy
import G29Log
import G29Graph
import G29Incidence
import G29IncidenceCycle
import G29IncidenceLeaf
import G29IncidenceTree
import G29IncidenceBridge
import G29Limits
import G29Restriction
import G29Trim
import G29Types
import G29TypesBound
import G29Boundary
import G29Examples
import G29Small
import G29SmallCases
import G29SmallPath
import G29CoefficientControls
import G29IncidenceControls
import G29TrimControls
import G29TypesControls
import Audit
import G29Audit
import G29CoefficientAudit
import G29IncidenceAudit
import G29LimitsAudit
import G29RestrictionAudit
import G29SmallAudit
import G29TrimAudit
import G29TypesAudit
open Lean Elab Command
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.maxSteps 50000
run_cmd do
  let modules : Array Name := #[`Target, `Pair, `Twins, `Leaves, `Transport, `Blocks, `Spine, `Forest, `Upper, `Lower, `Compare, `Cut, `Bridge, `Spectrum, `Complement, `ComplementBridge, `Build, `Colour, `Orbit, `Cayley, `CauchyGram, `SignedIncidence, `IncidenceMinors, `MinorConnected, `MatrixTree, `Assembly, `Encoding, `PlaneRep, `ComponentBound, `TargetSemantics, `SpectrumLower, `InvariantTrees, `CostCheck, `G29Coefficient, `G29Words, `G29Diameter, `G29Energy, `G29Log, `G29Graph, `G29Incidence, `G29IncidenceCycle, `G29IncidenceLeaf, `G29IncidenceTree, `G29IncidenceBridge, `G29Limits, `G29Restriction, `G29Trim, `G29Types, `G29TypesBound, `G29Boundary, `G29Examples, `G29Small, `G29SmallCases, `G29SmallPath, `G29CoefficientControls, `G29IncidenceControls, `G29TrimControls, `G29TypesControls, `Audit, `G29Audit, `G29CoefficientAudit, `G29IncidenceAudit, `G29LimitsAudit, `G29RestrictionAudit, `G29SmallAudit, `G29TrimAudit, `G29TypesAudit, `Join, `AdamDomain]
  let env ← getEnv
  let mods := env.header.moduleNames
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "module absent {m}"
    let md := env.header.moduleData[idx.toNat]!
    for ci in md.constants do
      let n := ci.name
      let r ← findDeclarationRanges? n
      let line := r.map (fun d => d.selectionRange.pos.line) |>.getD 0
      let last := r.map (fun d => d.range.endPos.line) |>.getD 0
      let uses := ci.getUsedConstantsAsSet.toList.filter fun a =>
        match env.getModuleIdxFor? a with
        | some j => modules.contains mods[j.toNat]!
        | _ => false
      let ax ← collectAxioms n
      let ty ← liftTermElabM do return (← Meta.ppExpr ci.type).pretty 160
      let row := Json.mkObj [("module",toJson m.toString), ("name",toJson n.toString),
        ("line",toJson line), ("end",toJson last), ("type",toJson ty),
        ("axioms",toJson (ax.map Name.toString)), ("unsafe",toJson ci.isUnsafe),
        ("uses",toJson (uses.map Name.toString))]
      IO.println row.compress
