module

public import FutureProof.Frontend.Diagnostics.Analysis

@[expose] public meta section

open Lean

namespace FutureProof

def classifyDiagnostic (operation : String) (error : Exception) (raw : String)
    (requirement : Option InterfaceRequirement) : String × String × String :=
  let contains := diagnosticContains raw
  let kernelMemory := raw.startsWith "(kernel) excessive memory consumption detected"
  let runtimeLimit := diagnosticRuntimeLimit error
  let requiredInterface := diagnosticInterfaceType? requirement
  if contains "Duplicate FutureProof universe level" then
    ("dsl.duplicate_universe", raw, "Declare each universe name once in a scope; use scope blocks for independent declarations.")
  else if contains "unknown universe level" then
    ("dsl.unknown_universe", if error.getRef.isIdent then s!"Unknown universe level {error.getRef.getId.eraseMacroScopes}." else "This universe level has not been declared.",
      "Declare universe names with universes(u, v); before using them in type_at(...), sort_at(...) or at_levels(...).")
  else if contains "too many explicit universe levels" then
    ("dsl.universe_arity", "This reference was given too many universe arguments.",
      "Supply no more than the reference’s declared universe parameters in at_levels(...); ordinary type arguments belong in its following call.")
  else if raw.startsWith "Universe level offset" then
    ("dsl.universe_offset", (raw.splitOn "\n").headD raw,
      "Use a smaller offset in type_at(...) or sort_at(...); larger compiler universe limits are backend interoperability settings.")
  else if runtimeLimit || kernelMemory || raw.startsWith "(kernel) deterministic timeout" || raw.startsWith "(kernel) deep recursion detected" then
    ("dsl.resource_limit", "The proof attempt reached its resource limit.",
      if kernelMemory then "Split the obligation into smaller independent claims or reduce the size of the input."
      else "Split the obligation into smaller independent claims or raise the solver heartbeat limit.")
  else if contains "interface scope requires an interface implementation" then
    ("dsl.interface_required", "using(...) needs an interface implementation.", "Pass an implementation value, such as the events or probability field of a model; its scope covers only the expression that follows.")
  else if contains "chain endpoints do not meet" then
    ("dsl.chain_disconnected", "This step does not start where the previous step ended.", "Check the intermediate values and the direction of each relation; annotate numeric values when their types differ.")
  else if contains "invalid 'calc' step" && contains "Trans" then
    ("dsl.chain_not_composable", "These relations have no composition rule.", "Use relations that compose, such as equals followed by equals, or <= followed by <; add an interface implementation for composing a custom relation.")
  else if contains "chain expects a relation" then
    ("dsl.relation_required", "A chain needs evidence linking two values.", "Use equality, an ordering relation, or another relation with a composition rule; for example a equals b, then b equals c.")
  else if error.toMessageData.hasTag (· == unknownIdentifierMessageTag) || contains "Unknown identifier" then
    ("dsl.unknown_name", if error.getRef.isIdent then s!"Unknown name {error.getRef.getId.eraseMacroScopes}." else "A referenced name is not available.", "Use a parameter, an earlier binding, or an imported declaration; check the spelling.")
  else if contains "#proof_graph expects a proof block" then
    ("dsl.graph_syntax", "The graph command needs a proof block.", "Write #proof_graph proof { ... return expression; } or #proof_graph_json proof { ... return expression; }.")
  else if contains "invalid DSL recipe" then
    ("dsl.syntax", "The repair recipe could not be parsed.", "Use assumption, reflexive, compute, using, simplify [...], arithmetic [...], all {...}, any {...}, or induction {...}; check brackets and semicolons.")
  else if requirement.any (·.numeralInType) then
    ("dsl.type_mismatch", "This numeric literal cannot be used as a type.", "Write an explicit type such as nat or str; use collection value syntax for numbers.")
  else if requirement.any (fun entry => entry.builtin.isSome && entry.unresolvedInputs) then
    ("dsl.type_annotation_required", "The input types are not specific enough to check this operation.", "Annotate the operands or the expression with their types, then check that the operation supports them.")
  else if let some builtin := requirement.bind (·.builtin) then
    (builtin.code, builtin.message, builtin.hint)
  else if requirement.any (·.unresolvedInputs) then
    ("dsl.type_annotation_required", "The input types are not specific enough to choose an interface implementation.", "Annotate the ambiguous input or supply the implementation explicitly; for example, use ([] : list[nat]) for an empty list of naturals.")
  else if requiredInterface.isSome then
    ("dsl.missing_implementation", "No matching interface implementation is available.", "Pass a matching implementation as a named argument; alternatively, add a requires parameter or provide an impl returning the required interface.")
  else if operation == "compute" then
    ("dsl.computation_failed", "Computation did not verify the goal.", "Check that the claim is true and its inputs are fully specified, or use a symbolic proof.")
  else if operation == "reflexive" then
    ("dsl.not_reflexive", "The goal cannot be closed by reflexivity.", "Use reflexive when both sides reduce to the same value; otherwise supply a lemma or another recipe.")
  else if operation == "assumption" then
    ("dsl.missing_evidence", "No available assumption establishes the goal.", "Supply matching evidence or choose another proof recipe.")
  else if contains "duplicate mutual function" then
    ("dsl.duplicate_name", "A mutual group declares the same function name twice.", "Give each fn in the group a distinct name.")
  else if contains "duplicate mutual data declaration" then
    ("dsl.duplicate_name", "A mutual group declares the same data type more than once.", "Give every enum in the group a distinct name.")
  else if contains "mutual function group" || contains "mutual data group" then
    ("dsl.mutual_group", "A mutual group needs declarations of one supported kind.", "Group fn declarations together, or group enum declarations together; do not mix the two kinds.")
  else if operation == "mutual data" && contains "Invalid mutually inductive types" && diagnosticContains raw.toLower "parameter" then
    ("dsl.mutual_parameters", "Enums in a recursive group have different parameters.", "Repeat the same parameter list on each enum; use returns(...) for arguments that vary between cases.")
  else if contains "Type mismatch" || contains "type mismatch" || contains "numerals are data" then
    ("dsl.type_mismatch", "The supplied value has the wrong type.", "Change the value or its type annotation; check function arguments and container elements.")
  else if contains "non positive occurrence" && (operation.startsWith "enum " || operation == "mutual data") then
    ("dsl.non_positive_recursion", "A recursive data type appears in a callback input.", "Store recursive values directly or return them from a callback; callback inputs must be independent of this recursive group.")
  else if contains "can only eliminate into" && contains "Prop" then
    ("dsl.proof_data_elimination", "This proof cannot be matched to choose a data value.", "Return a proposition from this match, or represent the choice with bool, optional[T], or a data enum.")
  else if contains "field must be a proof" then
    ("dsl.proof_record_field", "A proposition record cannot expose a data field.", "Use returns(Type) to store data, or keep only proof fields in a record declared returns(prop).")
  else if contains "Invalid universe polymorphic resulting type" then
    ("dsl.result_sort", "The result type must consistently describe evidence or data.", "Use returns(prop) for proof records, or returns(Type u) for data records.")
  else if contains "pattern variable" && contains "already used" then
    ("dsl.duplicate_pattern_name", "A case binds the same name more than once.", "Give each matched field a distinct name; use equality evidence to compare existing values.")
  else if contains "Not enough patterns" || contains "Too many patterns" then
    ("dsl.pattern_count", "A case has the wrong number of patterns.", "Provide one comma-separated pattern for each input in match(...).")
  else if contains "Invalid pattern" || contains "invalid pattern" then
    ("dsl.invalid_pattern", "A case pattern could not be checked.", "Use a constructor, a literal, or a binding name; write records as Record(field = name) and equality patterns as same().")
  else if contains "Missing cases" || contains "missing cases" then
    ("dsl.missing_cases", "Some inputs have no matching case.", "Add a case for every remaining constructor, or use a final named case to handle the remaining input.")
  else if contains "redundant alternative" || contains "Redundant alternative" then
    ("dsl.unreachable_case", "An earlier case already handles this input.", "Remove the unreachable case or put the more specific case before the general one.")
  else if contains "termination measure of a structurally recursive function" then
    ("dsl.recursion_measure", "A structural decrease must name one of the function parameters.", "Write decreases structurally(parameter); use decreases(expression) for a computed measure.")
  else if contains "well-founded recursion cannot be used" && contains "non-fixed" then
    ("dsl.termination", "Recursive calls repeat the same inputs.", "Recurse on a smaller input; decreases(...) cannot make an unchanged recursive call terminate.")
  else if contains "fail to show termination" || contains "failed to show termination" || contains "failed to prove termination" then
    ("dsl.termination", "Recursive calls could not be shown to get smaller.", "Recurse on a smaller part, or add decreases(measure) after returns(...); use decreases structurally(parameter) for constructor recursion.")
  else if contains "Invalid argument name" || contains "invalid argument name" then
    ("dsl.argument_name", "A named argument does not match the function signature.", "Use the parameter names from the function declaration and supply each argument once.")
  else if contains "failed to prove index is valid" then
    ("dsl.index_bounds", "This index is not known to be inside the collection.", "Use an index smaller than the collection length, supply a checked bounds fact, or use values[index]? and handle none.")
  else if contains "function reference requires an explicit call" then
    ("dsl.call_required", "This function needs to be called to produce a value.", "Call it with parentheses; use a fn(...) returns(...) type when you want to store or pass the function itself.")
  else if contains "function call groups do not match" then
    ("dsl.function_shape", "These functions take different argument groups.", "Call a factory first and pass the function it returns; match the declared fn(...) signature.")
  else if contains "value is not callable" then
    ("dsl.not_callable", "This value is not a function.", "Remove the parentheses after a data value, or call a function that accepts these arguments.")
  else if contains "missing function argument" || contains "too many function arguments" then
    ("dsl.argument_count", "The call has the wrong number of arguments.", "Supply each required parameter once; call a returned function with a separate pair of parentheses.")
  else if contains "duplicate function argument" then
    ("dsl.duplicate_argument", "An argument is supplied more than once.", "Supply each parameter once, using either its position or its name.")
  else if contains "positional argument after named argument" then
    ("dsl.argument_order", "A positional argument follows a named argument.", "Put positional arguments first, followed by name = value arguments.")
  else if contains "ambiguous collection name" then
    ("dsl.ambiguous_name", "More than one collection has this name.", "Use a qualified name to identify the collection you want to index.")
  else if contains "record values require named fields" then
    ("dsl.record_fields", "Record values need field names.", "Write Record(field = value); supply every required field and use each name once.")
  else if contains "is not known; cannot resolve field" then
    ("dsl.receiver_type_required", "The method receiver needs a type annotation.", "Give the receiver an explicit type before calling its method; for example, const action : io[nat] from ...;")
  else if contains "ambiguous pattern" then
    ("dsl.ambiguous_pattern", "A case name refers to more than one constructor.", "Use a qualified constructor name, or a DSL constructor such as success(value) or failure(reason).")
  else if contains "Fields missing" || contains "fields missing" || contains "invalid field" || contains "Invalid field" || contains "is not a field of structure" || contains "has already been specified" then
    ("dsl.record_fields", "The record fields do not match its declaration.", "Supply every required field, check field names, and use each name once.")
  else if contains "synthesize instance" then
    ("dsl.unsupported_operation", "The operation is not defined for these input types.", "Check operand types and add an explicit type annotation where inference is ambiguous.")
  else if contains "sorry/admit" then
    ("dsl.incomplete_proof", "The proof contains an unproved claim.", "Replace every unfinished claim with a checked proof or a proof recipe.")
  else if contains "unexpected proof axiom" then
    ("dsl.untrusted_axiom", "The result relies on an unproved assumption.", "Supply checked evidence instead of adding an axiom or an unfinished claim.")
  else if contains "invalid DSL repair block" || contains "excluded DSL repair syntax" then
    ("dsl.invalid_repair", "The repair block is empty or contains unsupported syntax.", "Write one or more at [path] from expression; replacements, using DSL expressions and derive recipes.")
  else if contains "proof replacement" && contains "mutual" then
    ("dsl.invalid_replacement", "The repair does not identify one expression in the function group.", "Use at [member, step, ...] from expression; qualify named bindings with their function name.")
  else if contains "proof replacement" then
    ("dsl.invalid_replacement", "A repair does not identify exactly one proof step.", "Use a unique step name, at followed by its index, or return; supply each target once.")
  else if contains "implementation target is not an interface" then
    ("dsl.interface_required", "An implementation must return an interface type.", "Declare an interface and use its type in returns(...); use fn for ordinary data values.")
  else if contains "proof planning expects" then
    ("dsl.draft_syntax", "The draft must declare a theorem, function, or implementation.", "Place a proof_theorem, fn, or impl declaration after #proof_plan or #proof_plan_json.")
  else if contains "proof hole requires" then
    ("dsl.hole_type_required", "The unfinished step needs an explicit type.", "Write solve name : goal from hole, or const name : type from hole.")
  else if contains "unfilled proof hole" then
    ("dsl.unresolved_hole", "A named proof hole has no solution.", "Supply a solution for each hole, or inspect the unfinished draft with #proof_plan.")
  else if contains "unresolved placeholders" || contains "placeholder" then
    ("dsl.unresolved_hole", "A value or proof hole is unresolved.", "Supply the missing value or proof and annotate ambiguous types.")
  else if contains "budget exhausted" || contains "maximum" || contains "heartbeats" then
    ("dsl.resource_limit", "The proof attempt reached its resource limit.", "Split the obligation into smaller independent claims or raise the solver heartbeat limit.")
  else if contains "list type expects" then
    ("dsl.type_syntax", "list[T] requires exactly one element type.", "Write list[nat] for a type and [...] for list values.")
  else if contains "array type expects" then
    ("dsl.type_syntax", "array[T] requires exactly one element type.", "Write array[nat] for a type and array(1, 2) for values; use array() for an empty value.")
  else if contains "optional type expects" then
    ("dsl.type_syntax", "optional[T] requires exactly one element type.", "Write optional[nat] for a value that can be some(number) or none.")
  else if contains "io type expects" then
    ("dsl.type_syntax", "io[T] requires exactly one result type.", "Write io[nat] for an action returning a natural number.")
  else if contains "state type expects" then
    ("dsl.type_syntax", "state[S, T] requires a store type and a value type.", "Write state[nat, nat] for a pure state transition returning a natural value and the next store.")
  else if contains "reader type expects" then
    ("dsl.type_syntax", "reader[E, T] requires an environment type and a value type.", "Write reader[nat, str] for a pure action reading a natural environment and returning text.")
  else if contains "result type expects" then
    ("dsl.type_syntax", "result[T, E] requires a value type and an error type.", "Write result[nat, str] for a natural result or a string error.")
  else if contains "tuple type expects" then
    ("dsl.type_syntax", "tuple[T, U] requires exactly two element types.", "Write tuple(nat, str) for the canonical tuple type, or tuple[nat, str] for a pair.")
  else if contains "collection indexing expects" then
    ("dsl.index_count", "Indexing requires exactly one index.", "Write values[index]; for nested collections use values[first][second].")
  else if contains "array value used as a type" then
    ("dsl.type_syntax", "An array value was used where a type is required.", "Write array[nat] for the type; use array(1, 2) for values.")
  else if contains "vec type expects" then
    ("dsl.type_syntax", "vec<T, N> requires an element type and a length.", "Write vec<nat, 3> for a type and vec<1, 2, 3> for a value.")
  else if contains "tuple expects" then
    ("dsl.type_syntax", "A tuple needs zero or at least two components.", "Use tuple(nat, bool) for a type and tuple(1, true) for a value; annotate tuples that contain types as data.")
  else if contains "algebra arguments must" then
    ("dsl.invalid_algebra_input", "Algebra inputs must be proof facts or names of definitions to expand.", "Use algebra [positive, relation, functionName]; put numeric values in the goal itself.")
  else if contains "differentiate arguments must" then
    ("dsl.invalid_calculus_input", "Differentiation inputs must be proof facts.", "Supply differentiability and any required positive or nonzero assumptions in differentiate [...].")
  else if contains "chain expects an equality" then
    ("dsl.equality_required", "A chain joins equality proofs.", "Supply proofs whose endpoints connect: a equals b, then b equals c.")
  else if contains "all expects" then
    ("dsl.invalid_decomposition", "all requires a conjunction or equivalence.", "Use all for independent parts of an and or iff goal; otherwise supply a recipe for the whole goal.")
  else if contains "all requires" then
    ("dsl.child_count", "all requires one recipe for each part of the goal.", "Supply two child recipes for an and or iff goal; nest all for nested goals.")
  else if contains "duplicate proof variable" then
    ("dsl.duplicate_name", "A binding name is defined more than once.", "Give each binding a distinct name.")
  else if contains "expects a proposition" || contains "expects an explicit proposition" then
    ("dsl.proposition_required", "This proof operation requires an explicit proposition.", "Annotate the proof with its goal; use const for data values.")
  else if operation == "algebra" then
    ("dsl.algebra_failed", "The algebra rules could not establish this statement.", "Supply the relevant equations and nonzero or positive conditions; include definition names that should be expanded.")
  else if operation == "differentiate" then
    ("dsl.calculus_failed", "The derivative rules could not establish this statement from the supplied assumptions.", "Check the derivative formula and supply differentiability and any required positive or nonzero conditions.")
  else if operation == "rewrite" then
    ("dsl.rewrite_failed", "The selected equalities did not establish the goal.", "Check the rewrite rules and their order; use using evidence to justify the remaining goal.")
  else if operation.startsWith "interface " then
    ("dsl.invalid_interface", "The interface declaration could not be checked.", "Check method types, proof laws, parent interfaces, the result type, and requested derivations.")
  else if operation.startsWith "implementation " then
    ("dsl.invalid_implementation", "The implementation does not satisfy its interface.", "Return a value of the declared interface, including each required method and a checked proof of each law.")
  else if operation == "mutual data" then
    ("dsl.invalid_enum", "The mutually recursive data declarations could not be checked.", "Check shared parameters, case result types, references between enums, and requested derivations.")
  else if operation.startsWith "enum " then
    ("dsl.invalid_enum", "The data type declaration could not be checked.", "Check case names, field types, result indices, and recursive occurrences of the data type.")
  else if operation.startsWith "function " then
    ("dsl.invalid_function", "The function declaration could not be checked.", "Check parameter names, the return type, and every branch of the function body.")
  else if operation == "struct" then
    ("dsl.invalid_struct", "The record declaration could not be checked.", "Check field types, parent records, and requested derivations.")
  else
    ("dsl.proof_failed", "The supplied expression or recipe did not establish the goal.", "Check the available assumptions and lemma types, or try a different proof recipe.")

end FutureProof
