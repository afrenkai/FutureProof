import FutureProof

/-- info: [{"column":8,"goal":"fn(nat) returns(nat)","index":0,"line":6,"name":"identity","parents":[],"search":false,"wave":0},{"column":8,"goal":"nat","index":1,"line":7,"name":"value","parents":[],"search":false,"wave":0},{"column":8,"goal":"nat","index":2,"line":8,"name":"combined","parents":[0,1],"search":false,"wave":1}] -/
#guard_msgs in
#proof_graph_json (proof {
  const identity = fun value : Nat => value;
  const value = 7;
  const combined = identity(value);
  return combined;
})

/-- info: [{"column":8,"goal":"p","index":0,"line":15,"name":"projected","parents":[],"search":true,"wave":0},{"column":8,"goal":"p","index":1,"line":16,"name":"recovered","parents":[0],"search":true,"wave":1}] -/
#guard_msgs in
#proof_graph_json (fun (p q : Prop) (hypothesis : p ∧ q) => proof {
  solve projected : p from hypothesis.left;
  solve recovered : p from (by assumption);
  return recovered;
})
