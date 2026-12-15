import Lean.Data.Lsp
import Lean.Data.Lsp.Ipc
import Lean.Util.Path

open Lean Lsp Ipc

def forwardRepair (source : String) : IO String := do
  let [header, first, second] := source.splitOn " := (by\n"
    | throw <| IO.userError "expected two forward transport proofs"
  let [firstBody, middle] := first.splitOn ";\n"
    | throw <| IO.userError "expected first proof boundary"
  let [secondBody, result] := second.splitOn ";\n"
    | throw <| IO.userError "expected second proof boundary"
  let prefixText := header.replace "proof_theorem" "proof_fill\nproof_theorem"
  let replacements := "} with {\n  forwardFlux from (by\n" ++ firstBody ++
    ";\n  transportedFlux from (by\n" ++ secondBody ++ ";\n}"
  return prefixText ++ ";\n" ++ middle ++ ";\n" ++ result.replace "\n}\n" ("\n" ++ replacements ++ "\n")

def measureEdit (uri : DocumentUri) (version : Nat) (body : String) :
    IpcM (Nat × PublishDiagnosticsParams) := do
  let start ← IO.monoNanosNow
  if version == 1 then
    writeNotification ⟨"textDocument/didOpen", {
      textDocument := { uri, languageId := "lean", version, text := body } : DidOpenTextDocumentParams }⟩
  else
    writeNotification ⟨"textDocument/didChange", {
      textDocument := { uri, version? := some version }
      contentChanges := #[.fullChange body] : DidChangeTextDocumentParams }⟩
  let some reply ← collectDiagnostics version uri version
    | throw <| IO.userError "no diagnostics received"
  let elapsed := (← IO.monoNanosNow) - start
  unless reply.param.uri == uri && reply.param.version? == some version do
    throw <| IO.userError "stale diagnostics"
  return (elapsed, reply.param)

def checkEdit (uri : DocumentUri) (version : Nat) (body : String) (broken : Bool) (name : String) : IpcM Nat := do
  let (elapsed, response) ← measureEdit uri version body
  let diagnostics := response.diagnostics
  let failed := diagnostics.any fun diagnostic => diagnostic.severity? == some .error
  unless failed == broken &&
      (broken || diagnostics.any fun diagnostic => diagnostic.message.contains name) do
    throw <| IO.userError (toJson response).compress
  return elapsed

def momentEdits (directory : String) (retry : Bool) : IO (Array (String × String × String)) := do
  let moments ← IO.FS.readFile s!"{directory}/Moments.lean"
  let modes := if retry then #["retained", "declarations", "recheck", "last"]
    else #["staged", "declarations", "ordinary", "last"]
  modes.mapM fun mode => do
    let source ← IO.FS.readFile s!"{directory}/{mode}.lean"
    let fixed := ((source.replace "import Moments" moments).replace "#proof_timer_start" "").replace
      "#proof_timer_finish" "#check momentTable"
    let broken := fixed.replace "unfold Moments.moment16; grind" "exact True.intro"
    return (mode, broken, fixed)

def forwardEdits : IO (Array (String × String × String)) := do
  let native ← IO.FS.readFile "benchmarks/ForwardNative.lean"
  let repaired ← forwardRepair (← IO.FS.readFile "examples/sde_ode.lean")
  #["serial", "fifo", "radix", "native"].mapM fun mode => do
    let order := if mode == "fifo" then "fifo" else "radix"
    let limit := if mode == "serial" then 1 else 8
    let options := s!"set_option futureproof.repairOrder \"{order}\"\nset_option futureproof.maxWorkers {limit}\n"
    let original := if mode == "native" then native else repaired
    let name := if mode == "native" then "forwardTransportNative" else "forwardTransport"
    let source := original.replace "namespace FutureProof" (options ++ "namespace FutureProof")
    let fixed := source.replace "end FutureProof" ("#check " ++ name ++ "\nend FutureProof")
    return (mode, fixed.replace "ne_of_gt (positive point)" "True.intro", fixed)

structure RepairReplay where
  id : Nat
  mode : String
  initial : String
  retry : String
  deriving FromJson

def replay (path : String) (immediate : Bool) : IO Unit := do
  let uri := System.Uri.pathToUri ((← IO.currentDir) / "RepairReplay.lean")
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let options := if immediate then #["-Dserver.reportDelayMs=0"] else #[]
  runWith "lean" (options.push "--server") do
    writeRequest ⟨0, "initialize", { capabilities := {} : InitializeParams }⟩
    discard <| readResponseAs 0 InitializeResult
    writeNotification ⟨"initialized", InitializedParams.mk⟩
    discard <| checkEdit uri 1 "import FutureProof\nopen FutureProof\n#check True.intro\n" false "True.intro"
    let mut version := 2
    for line in lines do
      if line.isEmpty then continue
      let row : RepairReplay ← IO.ofExcept (Json.parse line >>= fromJson?)
      for source in #[row.initial, row.retry] do
        let (elapsed, response) ← measureEdit uri version source
        let errors := response.diagnostics.filter fun item => item.severity? == some .error
        let checked := response.diagnostics.any fun item => item.message.contains "repaired"
        if errors.isEmpty && !checked then throw <| IO.userError "no final declaration"
        IO.println (Json.mkObj [("id", toJson row.id), ("mode", toJson row.mode),
          ("ns", toJson elapsed), ("passed", toJson errors.isEmpty),
          ("error", toJson (errors[0]?.map fun item => (item.message.take 240).toString))]).compress
        version := version + 1
        if errors.isEmpty || row.initial == row.retry then break
    shutdown version
    discard waitForExit

def main (args : List String) : IO Unit := do
  if let ["--replay", path] := args then return ← replay path true
  if let ["--replay", path, "default"] := args then return ← replay path false
  let rounds := (args.headD "12").toNat!
  let (edits, file, expected) ← match args[1]? with
    | some directory => pure (← momentEdits directory (args[3]? == some "retry"), "MomentEdit.lean", "momentTable")
    | none => pure (← forwardEdits, "examples/sde_ode.lean", "forwardTransport")
  let uri := System.Uri.pathToUri ((← IO.currentDir) / file)
  let options := if args[2]? == some "immediate" then #["-Dserver.reportDelayMs=0"] else #[]
  runWith "lean" (options.push "--server") do
    writeRequest ⟨0, "initialize", { capabilities := {} : InitializeParams }⟩
    discard <| readResponseAs 0 InitializeResult
    writeNotification ⟨"initialized", InitializedParams.mk⟩
    let mut version := 1
    for round in [:rounds + 1] do
      for slot in [:edits.size] do
        let (mode, broken, fixed) := edits[(slot + round) % edits.size]!
        let failure ← checkEdit uri version broken true expected
        let success ← checkEdit uri (version + 1) fixed false expected
        IO.println (Json.mkObj [("round", toJson round), ("mode", toJson mode),
          ("brokenNs", toJson failure), ("fixedNs", toJson success)]).compress
        version := version + 2
    shutdown version
    discard waitForExit
