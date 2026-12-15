module

public import FutureProof.Backend.Scheduling.Graph
public import FutureProof.Frontend.Diagnostics
public meta import FutureProof.Backend.Scheduling.Graph

@[expose] public meta section

open Lean Elab Term Meta

register_option futureproof.graph : Bool := {
  defValue := false
  descr := "Display the resolved proof dependency graph"
}

register_option futureproof.graphJson : Bool := {
  defValue := false
  descr := "Display the resolved proof dependency graph as JSON"
}

namespace FutureProof

def describeGraph (nodes : Array Node) (resolved : Array Dependency) : TermElabM (Array GraphNode) := do
  let mut described : Array GraphNode := #[]
  let fileMap ← getFileMap
  for dependency in resolved do
    let node := nodes[dependency.index]!
    let position := fileMap.toPosition (node.step.id.raw.getPos?.getD 0)
    let goal ← diagnosticExpression node.type
    described := described.push {
      index := dependency.index
      name := node.step.id.getId.eraseMacroScopes.toString
      parents := dependency.parents
      wave := dependency.wave
      search := node.job?.isSome
      goal, line := position.line, column := position.column
    }
  return described

def graph (nodes : Array Node) : TermElabM (Array GraphNode) :=
  describeGraph nodes (dependencies nodes)

def reportResolvedGraph (nodes : Array Node) : TermElabM Unit := do
  let options ← getOptions
  unless futureproof.graph.get options || futureproof.graphJson.get options do
    return
  let graph ← graph nodes
  if futureproof.graphJson.get options then
    logInfo (toJson graph).compress
  else
    for node in graph do
      let names := node.parents.toList.map fun index => graph[index]!.name
      logInfo m!"wave {node.wave}: {node.name} (parents: [{String.intercalate ", " names}])"

def buildProofBody (nodes : Array Node) (order : Array Nat) (result : Expr)
    (abstractMissing : Bool := false) : TermElabM Expr := do
  let bindings := order.map fun index => nodes[index]!.binding
  let mut body := result.abstract bindings
  for offset in [:order.size] do
    let position := order.size - 1 - offset
    let node := nodes[order[position]!]!
    let type := node.type.abstractRange position bindings
    if let some value := node.value? then
      body := .letE node.step.id.getId type (value.abstractRange position bindings) body false
    else if abstractMissing then
      body := .lam node.step.id.getId type body .default
    else
      throwErrorAt node.step.id "proof obligation was not completed"
  return body

def assemble (nodes : Array Node) (result : Expr) : TermElabM Expr := do
  reportResolvedGraph nodes
  buildProofBody nodes (Array.range nodes.size) result

end FutureProof
