module

public import FutureProof.Backend.Functions

@[expose] public section

open Lean

namespace FutureProof

abbrev io := IO
abbrev state (store : Type u) (value : Type u) := StateM store value
abbrev reader (environment : Type u) (value : Type u) := ReaderM environment value

@[inline] def transition :
    fn(implicit store : Type u, implicit value : Type u,
      step : fn(store) returns(tuple(value, store))) returns(state[store, value]) :=
  fun {store value} step initial => step initial

@[inline] def reading :
    fn(implicit environment : Type u, implicit value : Type u,
      project : fn(environment) returns(value)) returns(reader[environment, value]) :=
  fun {environment value} project context => project context

@[inline] def runState :
    fn(implicit store : Type u, implicit value : Type u,
      action : state[store, value], initial : store) returns(tuple(value, store)) :=
  fun {store value} action initial => action initial

@[inline] def runReader :
    fn(implicit environment : Type u, implicit value : Type u,
      action : reader[environment, value], context : environment) returns(value) :=
  fun {environment value} action context => action context

/-- Release runs after successful acquisition, including when consumption raises an I/O error. -/
def withResource :
    fn(implicit resource : Type, implicit value : Type,
      acquire : io[resource], release : fn(resource) returns(io[Unit]),
      consume : fn(resource) returns(io[value])) returns(io[value]) :=
  fun {resource value} acquire release consume =>
    acquire.bind fun handle => tryFinally (consume handle) (release handle)

abbrev result (value : Type u) (error : Type v) := Except error value

@[match_pattern] abbrev success {value : Type u} {error : Type v}
    (item : value) : Except error value := Except.ok item

@[match_pattern] abbrev failure {value : Type u} {error : Type v}
    (reason : error) : Except error value := Except.error reason

def recover {error : Type u} {action : Type v → Type w} {value : Type v}
    [MonadExcept error action] (operation : action value)
    (handler : error → action value) : action value :=
  tryCatch operation handler

/-- The right action is deferred and evaluated according to the applicative instance. -/
@[inline] def lift2 {effect : Type u → Type v} {first second output : Type u}
    [Applicative effect] (combine : fn(first, second) returns(output))
    (left : effect first) (right : fn() returns(effect second)) : effect output :=
  Seq.seq (Functor.map combine left) right

end FutureProof

syntax:max (name := resultSuccess) dslSyntax("success(" term ")") : term
syntax:max (name := resultFailure) dslSyntax("failure(" term ")") : term

macro_rules
  | `(success($value:term)) => `(FutureProof.success $value)
  | `(failure($reason:term)) => `(FutureProof.failure $reason)
