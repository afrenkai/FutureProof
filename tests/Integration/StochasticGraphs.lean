import DHT.Diffusion
import DHT.IntegralBridge
import DHT.MeasureChange
import DHT.ContinuousIntegral

open Lean Elab Term Meta FutureProof FutureProof.Planning

namespace StochasticGraphTests

def withSource (path : String) (name : Name) (check : Source → Command.CommandElabM Unit)
    : Command.CommandElabM Unit := do
  let contents ← IO.FS.readFile path
  let input := Parser.mkInputContext contents path
  let (header, initialState, initialMessages) ← Parser.parseHeader input
  discard <| pure header
  withReader (fun context : Command.Context => {context with fileName := path, fileMap := FileMap.ofString contents}) <|
    Command.withScope (fun scope => {scope with currNamespace := .anonymous, openDecls := []}) do
      let mut parserState := initialState
      let mut messages := initialMessages
      repeat
        let (command, nextState, nextMessages) := Parser.parseCommand input
          {env := ← getEnv, options := ← getOptions} parserState messages
        parserState := nextState
        messages := nextMessages
        if messages.hasErrors then
          for message in messages.toArray do logMessage message
          throwError "could not parse proof source: {path}"
        if Parser.isTerminalCommand command then throwError "proof source was not found: {path}: {name}"
        if command.isOfKind `proofTheorem && command[1].getId == name then
          let source ← liftMacroM (parseSource command)
          let source := {source with name := mkIdentFrom source.name (source.name.getId.appendAfter "_sourceGraphProbe")}
          let fullName := (← getCurrNamespace) ++ source.name.getId
          withRef command <| check source
          if (← getEnv).contains fullName then throwError "source inspection published its probe: {fullName}"
          return
        if #[`Lean.Parser.Command.namespace, `Lean.Parser.Command.section, `Lean.Parser.Command.end,
            `Lean.Parser.Command.open, `Lean.Parser.Command.universe, `Lean.Parser.Command.variable,
            `Lean.Parser.Command.set_option].contains command.getKind then
          Command.elabCommand command

partial def replaceSolveSyntax (nodeSource : Syntax) (selected : Name) (replacement : Term)
    : MacroM (Syntax × Nat) := do
  if let `(proofStmt| solve $name:ident : $goal:term from $evidence:term;) := nodeSource then
    discard <| pure evidence
    if name.getId.eraseMacroScopes == selected then
      let changed ← withRef nodeSource `(proofStmt| solve $name:ident : $goal:term from $replacement:term;)
      return (changed.raw, 1)
  match nodeSource with
  | .node information kind children =>
      let changed ← children.mapM fun child => replaceSolveSyntax child selected replacement
      return (.node information kind (changed.map (·.1)),
        changed.foldl (fun count child => count + child.2) 0)
  | other => return (other, 0)

def replaceSolve (source : Source) (selected : Name) (replacement : Term) : MacroM Source := do
  let changed ← source.steps.mapM fun step => replaceSolveSyntax step.raw selected replacement
  unless changed.foldl (fun count step => count + step.2) 0 == 1 do
    Macro.throwError "source obligation was not found exactly once: {selected}"
  return {source with steps := changed.map (fun step => ⟨step.1⟩)}

def namedNode (draft : Draft) (name : String) : Command.CommandElabM DraftNode := do
  let some node := draft.nodes.find? (fun node => node.name == name)
    | throwError "missing source node: {name}"
  return node

def checkTransform (source : Source) : Command.CommandElabM Unit := do
  let complete ← inspectSource source
  unless complete.complete && complete.declarationChecked && complete.nodes.size == 5 &&
      complete.nodes.map (·.parents) == #[#[], #[0], #[0], #[], #[1, 2, 3]] &&
      complete.nodes.map (·.wave) == #[0, 1, 1, 0, 2] do
    throwError "current transform source lost its dependency graph: {(toJson complete).compress}"
  for (replacement, status) in #[(← `(hole), Status.open), (← `(True.intro), Status.failed)] do
    let broken ← liftMacroM <| replaceSolve source `harmonic replacement
    let draft ← inspectSource broken
    unless !draft.complete && !draft.declarationChecked &&
        draft.nodes.map (·.status) == #[status, .waiting, .waiting, .checked, .waiting] &&
        draft.nodes[1]!.waitingOn == #[0] && draft.nodes[2]!.waitingOn == #[0] &&
        draft.nodes[4]!.waitingOn == #[0] do
      throwError "an unfinished harmonicity claim blocked independent drift or escaped validation: {(toJson draft).compress}"
    if status == .failed then
      unless draft.nodes[0]!.diagnostic.any (fun diagnostic =>
          (diagnostic.getObjValAs? String "code").toOption == some "dsl.type_mismatch") do
        throwError "a failed source obligation lost its DSL diagnostic"
  let mut broken := source
  for name in #[`harmonic, `measureChange, `noiseIntegral, `dynamics] do
    broken ← liftMacroM <| replaceSolve broken name (← `(hole))
  let draft ← inspectSource broken
  unless draft.nodes.map (·.status) == #[.open, .open, .open, .open, .waiting] &&
      draft.nodes[4]!.parents == #[1, 2, 3] do
    throwError "current transform holes are not independently repairable"
  for node in draft.nodes do
    if #["MathFin", "MeasureTheory", "SurfaceRegularity", "∀"].any (diagnosticContains node.goal) then
      throwError "a stochastic repair goal exposed backend vocabulary: {node.goal}"

def checkIntegralBridge (source : Source) : Command.CommandElabM Unit := do
  let complete ← inspectSource source
  unless complete.complete && complete.declarationChecked do
    throwError "the current integral bridge source is incomplete: {(toJson complete).compress}"
  let localized ← namedNode complete "localizedLimit"
  let bounded ← namedNode complete "boundedLimit"
  let uniqueness ← namedNode complete "sameLimit"
  unless !localized.parents.contains bounded.index && !bounded.parents.contains localized.index &&
      uniqueness.parents.contains localized.index && uniqueness.parents.contains bounded.index do
    throwError "the current bridge source no longer has independent convergence obligations"
  for (replacement, status) in #[(← `(hole), Status.open), (← `(True.intro), Status.failed)] do
    let broken ← liftMacroM <| replaceSolve source `localizedLimit replacement
    let draft ← inspectSource broken
    let localized ← namedNode draft "localizedLimit"
    let bounded ← namedNode draft "boundedLimit"
    let uniqueness ← namedNode draft "sameLimit"
    let canonical ← namedNode draft "canonical"
    unless !draft.complete && !draft.declarationChecked && localized.status == status &&
        bounded.status == .checked && canonical.status == .checked &&
        uniqueness.status == .waiting && uniqueness.waitingOn == #[localized.index] &&
        draft.nodes[draft.result]!.status == .waiting do
      throwError "an unfinished convergence claim blocked independent bridge work or escaped validation: {(toJson draft).compress}"
    if status == .failed then
      unless localized.diagnostic.any (fun diagnostic =>
          (diagnostic.getObjValAs? String "code").toOption == some "dsl.type_mismatch") do
        throwError "a failed convergence claim lost its DSL diagnostic"

def checkDisplayedNodeType (node : DraftNode) : Command.CommandElabM Unit := do
  let parse (text : String) : Command.CommandElabM Term := do
    match Parser.runParserCategory (← getEnv) `term text with
    | .ok parsed => return ⟨parsed⟩
    | .error message => throwError "surface display did not parse: {text}: {message}"
  let mut closed ← parse node.goal
  for fact in node.context.reverse do
    let type ← parse fact.type
    let name := mkIdent (Name.mkSimple fact.name)
    closed ← liftMacroM `(forall ($name:ident : $type:term), $closed:term)
  Command.runTermElabM fun sectionVariables => do
    discard <| pure sectionVariables
    let type ← elabType closed
    discard <| ensureComplete closed type

def checkSurfaceLogarithm (source : Source) : Command.CommandElabM Unit := do
  let complete ← inspectSource source
  unless complete.complete && complete.declarationChecked && complete.nodes.size == 12 do
    throwError "the current surface logarithm source is incomplete: {(toJson complete).compress}"
  for node in complete.nodes do checkDisplayedNodeType node
  let obligations := #["quotientCurvature", "logarithmicTime", "logarithmicSpace",
    "continuousLogTime", "continuousLogSpace", "continuousLogCurvature"]
  let result := complete.nodes[complete.result]!
  let indices ← obligations.mapM fun name => return (← namedNode complete name).index
  unless result.parents == indices do
    throwError "surface construction no longer uses all six independent obligations"
  for (replacement, status) in #[(← `(hole), Status.open), (← `(True.intro), Status.failed)] do
    let broken ← liftMacroM <| replaceSolve source `quotientCurvature replacement
    let draft ← inspectSource broken
    let curvature ← namedNode draft "quotientCurvature"
    unless !draft.complete && !draft.declarationChecked && curvature.status == status &&
        draft.nodes[draft.result]!.status == .waiting &&
        draft.nodes[draft.result]!.waitingOn == #[curvature.index] do
      throwError "unfinished curvature escaped final surface validation"
    for name in obligations.extract 1 obligations.size do
      unless (← namedNode draft name).status == .checked do
        throwError "unfinished curvature blocked independent surface evidence: {name}"
    if status == .failed then
      unless curvature.diagnostic.any (fun diagnostic =>
          (diagnostic.getObjValAs? String "code").toOption == some "dsl.type_mismatch") do
        throwError "failed curvature lost its DSL diagnostic"
  let innerSlope ← namedNode complete "sameSlope"
  let derivative ← namedNode complete "quotientDerivative"
  unless derivative.path == #[1, 0, 2] && !derivative.parents.contains innerSlope.index do
    throwError "the quotient derivative unexpectedly depends on the algebraic slope identity"
  for (replacement, status) in #[(← `(hole), Status.open), (← `(True.intro), Status.failed)] do
    let broken ← liftMacroM <| replaceSolve source `sameSlope replacement
    let draft ← inspectSource broken
    let slope ← namedNode draft "sameSlope"
    let derivative ← namedNode draft "quotientDerivative"
    let curvature ← namedNode draft "quotientCurvature"
    unless !draft.complete && !draft.declarationChecked && slope.status == status &&
        derivative.status == .checked && curvature.status == .waiting &&
        draft.nodes[draft.result]!.status == .waiting do
      throwError "unfinished slope algebra blocked independent differentiation or escaped validation"
    for name in obligations.extract 1 obligations.size do
      unless (← namedNode draft name).status == .checked do
        throwError "unfinished slope algebra blocked independent surface evidence: {name}"

  let mut openSource := source
  for name in obligations do
    openSource ← liftMacroM <| replaceSolve openSource (Name.mkSimple name) (← `(hole))
  let draft ← inspectSource openSource
  unless !draft.complete && !draft.declarationChecked &&
      draft.nodes[draft.result]!.waitingOn == indices do
    throwError "all surface obligations were not exposed as repair prerequisites"
  for name in obligations do
    unless (← namedNode draft name).status == .open do
      throwError "a surface hole could not be inspected: {name}"

run_cmd withSource "examples/DHT/Diffusion.lean" `Diffusion.transform checkTransform
run_cmd withSource "examples/DHT/IntegralBridge.lean" `bounded_integral_terminal checkIntegralBridge

run_cmd withSource "examples/DHT/SmoothSurface.lean" `SurfaceRegularity.logarithm checkSurfaceLogarithm

def checkDiagnosticGoalMeaning (goal : Expr) : TermElabM Unit := do
  let displayed ← diagnosticExpression goal
  let parsed ← match Parser.runParserCategory (← getEnv) `term displayed with
    | .ok parsed => pure (⟨parsed⟩ : Term)
    | .error message => throwError "displayed mathematical goal did not parse: {message}"
  let replayed ← ensureComplete parsed (← elabType parsed)
  unless ← isDefEq goal replayed do
    throwError "displayed mathematical goal changed its proposition: {displayed}"

run_cmd Command.runTermElabM fun sectionVariables => do
  discard <| pure sectionVariables
  for (name, count) in #[(`DHT.Stochastic.SurfaceRegularity.logarithm, 6),
      (`DHT.Stochastic.SurfaceRegularity.continuousTimePartial, 5),
      (`DHT.Stochastic.riemann_sum_stronglyMeasurable, 8)] do
    let information ← getConstInfo name
    forallBoundedTelescope information.type (some count) fun parameters goal => do
      unless parameters.size == count do throwError "mathematical display probe lost its context"
      checkDiagnosticGoalMeaning goal
  let scalar ← elabType (← `(Continuous(lambda (value : real): value)))
  checkDiagnosticGoalMeaning scalar

def checkMeasureProbability (source : Source) : Command.CommandElabM Unit := do
  let complete ← inspectSource source
  unless complete.complete && complete.declarationChecked &&
      complete.nodes.map (·.parents) == #[#[], #[], #[], #[2], #[], #[3, 4], #[5], #[0, 1, 6]] do
    throwError "density normalization lost its independent obligations: {(toJson complete).compress}"
  for node in complete.nodes do checkDisplayedNodeType node
  for (replacement, status) in #[(← `(hole), Status.open), (← `(True.intro), Status.failed)] do
    for selected in #["integrableRatio", "nonnegativeRatio", "unitMeanRatio", "equalMeans"] do
      let broken ← liftMacroM <| replaceSolve source (Name.mkSimple selected) replacement
      let draft ← inspectSource broken
      let selectedNode ← namedNode draft selected
      unless !draft.complete && !draft.declarationChecked && selectedNode.status == status &&
          draft.nodes[draft.result]!.status == .waiting &&
          draft.nodes[draft.result]!.waitingOn == #[selectedNode.index] do
        throwError "unfinished density evidence escaped probability checking: {selected}"
      for independent in #["integrableRatio", "nonnegativeRatio", "initialMean"] do
        if independent != selected then
          unless (← namedNode draft independent).status == .checked do
            throwError "unfinished density evidence blocked an independent claim: {selected}: {independent}"
      if selected == "equalMeans" then
        unless (← namedNode draft "terminalMean").status == .waiting &&
            (← namedNode draft "unitMeanRatio").status == .waiting do
          throwError "density mean dependencies lost their repair boundary"
      if status == .failed then
        unless selectedNode.diagnostic.any (fun diagnostic =>
            (diagnostic.getObjValAs? String "code").toOption == some "dsl.type_mismatch") do
          throwError "failed density evidence lost its DSL diagnostic"
  let mut openSource := source
  for name in #[`integrableRatio, `nonnegativeRatio, `unitMeanRatio] do
    openSource ← liftMacroM <| replaceSolve openSource name (← `(hole))
  let draft ← inspectSource openSource
  unless !draft.complete && !draft.declarationChecked &&
      draft.nodes.map (·.status) == #[.open, .open, .checked, .checked, .checked, .checked, .open, .waiting] &&
      draft.nodes[draft.result]!.waitingOn == #[0, 1, 6] do
    throwError "probability certification did not wait for all three density obligations"

def checkMeasureEquivalence (source : Source) : Command.CommandElabM Unit := do
  let complete ← inspectSource source
  unless complete.complete && complete.declarationChecked &&
      complete.nodes.map (·.parents) == #[#[], #[], #[1], #[0, 2]] do
    throwError "measure equivalence lost its independent directions"
  for node in complete.nodes do checkDisplayedNodeType node
  for (replacement, status) in #[(← `(hole), Status.open), (← `(True.intro), Status.failed)] do
    let broken ← liftMacroM <| replaceSolve source `positiveRatio replacement
    let draft ← inspectSource broken
    unless !draft.complete && !draft.declarationChecked &&
        draft.nodes.map (·.status) == #[.checked, status, .waiting, .waiting] &&
        draft.nodes[draft.result]!.waitingOn == #[1] do
      throwError "unfinished positivity blocked forward absolute continuity or escaped checking"

run_cmd withSource "examples/DHT/MeasureChange.lean" `hMeasure_probability checkMeasureProbability
run_cmd withSource "examples/DHT/MeasureChange.lean" `hMeasure_equivalent checkMeasureEquivalence

def checkRateReplacement (source : Source) : Command.CommandElabM Unit := do
  let complete ← inspectSource source
  unless complete.complete && complete.declarationChecked do
    throwError "the continuous integral rate replacement source is incomplete"
  for node in complete.nodes do checkDisplayedNodeType node
  let sums ← namedNode complete "sameSums"
  let approximation ← namedNode complete "approximation"
  unless approximation.parents.contains sums.index do
    throwError "rate replacement no longer transports the checked Riemann sums"
  for (replacement, status) in #[(← `(hole), Status.open), (← `(True.intro), Status.failed)] do
    let broken ← liftMacroM <| replaceSolve source `sameSums replacement
    let draft ← inspectSource broken
    let sums ← namedNode draft "sameSums"
    let approximation ← namedNode draft "approximation"
    unless !draft.complete && !draft.declarationChecked && sums.status == status &&
        approximation.status == .waiting && approximation.waitingOn == #[sums.index] &&
        draft.nodes[draft.result]!.status == .waiting do
      throwError "unfinished Riemann sum equality escaped continuous integral validation"
    if status == .failed then
      unless sums.diagnostic.any (fun diagnostic =>
          (diagnostic.getObjValAs? String "code").toOption == some "dsl.type_mismatch") do
        throwError "failed Riemann sum equality lost its DSL diagnostic"

run_cmd withSource "examples/DHT/ContinuousIntegral.lean" `ContinuousItoIntegralOn.congr_rate checkRateReplacement

end StochasticGraphTests
