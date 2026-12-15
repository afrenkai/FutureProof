module

public import Lean
public import Init.Data.List.Scan.Lemmas

@[expose] public section

set_option linter.unusedVariables false

namespace FutureProof.Collections

universe inputLevel outputLevel

structure Execution where
  workers : Nat := 4
  minChunkSize : Nat := 256
  deriving Inhabited, Repr

def Execution.depth (execution : Execution) : Nat :=
  (max 1 execution.workers).log2

set_option linter.unusedVariables false in
def transform (depth minChunkSize : Nat)
    (operation : Array α → Array β) (values : Array α) : Array β :=
  match depth with
  | 0 => operation values
  | remaining + 1 =>
      if values.size < 2 * max 1 minChunkSize then operation values
      else
        let middle := values.size / 2
        let left := Task.spawn (fun token =>
          transform remaining minChunkSize operation (values.extract 0 middle))
        let right := transform remaining minChunkSize operation (values.extract middle values.size)
        left.get ++ right

theorem transform_eq (depth minChunkSize : Nat) (operation : Array α → Array β)
    (appendLaw : ∀ first second, operation (first ++ second) = operation first ++ operation second)
    (values : Array α) :
    transform depth minChunkSize operation values = operation values := by
  induction depth generalizing values with
  | zero => rfl
  | succ remaining inductionHypothesis =>
      simp only [transform]
      split
      · rfl
      · simp only [Task.spawn, inductionHypothesis]
        rw [← appendLaw, Array.extract_append_extract]
        simp [Nat.div_le_self]

def mapArrayRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → β) (values : Array α) : Array β :=
  transform execution.depth execution.minChunkSize (Array.map callback) values

theorem mapArrayRuntime_eq (execution : Execution) (callback : α → β) (values : Array α) :
    mapArrayRuntime execution callback values = values.map callback :=
  transform_eq execution.depth execution.minChunkSize (Array.map callback)
    (fun first second => Array.map_append) values

@[reducible] def mapArray (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → β) (values : Array α) : Array β :=
  values.map callback

def filterArrayRuntime (execution : Execution) {α : Type inputLevel}
    (predicate : α → Bool) (values : Array α) (start := 0) (stop := values.size) : Array α :=
  if start = 0 ∧ stop = values.size then
    transform execution.depth execution.minChunkSize (fun chunk => chunk.filter predicate) values
  else values.filter predicate start stop

theorem filterArrayRuntime_eq (execution : Execution) (predicate : α → Bool)
    (values : Array α) (start stop : Nat) :
    filterArrayRuntime execution predicate values start stop = values.filter predicate start stop := by
  simp only [filterArrayRuntime]
  split
  · rename_i bounds
    rcases bounds with ⟨rfl, rfl⟩
    exact transform_eq execution.depth execution.minChunkSize (fun chunk => chunk.filter predicate)
      (fun first second => Array.filter_append (by simp)) values
  · rfl

@[reducible] def filterArray (execution : Execution) {α : Type inputLevel}
    (predicate : α → Bool) (values : Array α) (start := 0) (stop := values.size) : Array α :=
  values.filter predicate start stop

def filterMapArrayRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → Option β) (values : Array α) (start := 0) (stop := values.size) : Array β :=
  if start = 0 ∧ stop = values.size then
    transform execution.depth execution.minChunkSize (fun chunk => chunk.filterMap callback) values
  else values.filterMap callback start stop

theorem filterMapArrayRuntime_eq (execution : Execution) (callback : α → Option β)
    (values : Array α) (start stop : Nat) :
    filterMapArrayRuntime execution callback values start stop = values.filterMap callback start stop := by
  simp only [filterMapArrayRuntime]
  split
  · rename_i bounds
    rcases bounds with ⟨rfl, rfl⟩
    exact transform_eq execution.depth execution.minChunkSize (fun chunk => chunk.filterMap callback)
      (fun first second => Array.filterMap_append (by simp)) values
  · rfl

@[reducible] def filterMapArray (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → Option β) (values : Array α) (start := 0) (stop := values.size) : Array β :=
  values.filterMap callback start stop

def flatMapArrayRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → Array β) (values : Array α) : Array β :=
  transform execution.depth execution.minChunkSize (Array.flatMap callback) values

theorem flatMapArrayRuntime_eq (execution : Execution) (callback : α → Array β) (values : Array α) :
    flatMapArrayRuntime execution callback values = values.flatMap callback :=
  transform_eq execution.depth execution.minChunkSize (Array.flatMap callback)
    (fun first second => Array.flatMap_append) values

@[reducible] def flatMapArray (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → Array β) (values : Array α) : Array β :=
  values.flatMap callback

def onList (execution : Execution) (sequential : List α → List β)
    (parallel : Array α → Array β) (values : List α) : List β :=
  if execution.workers < 2 ∨ values.length < 2 * max 1 execution.minChunkSize then sequential values
  else (parallel values.toArray).toList

def mapListRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → β) (values : List α) : List β :=
  onList execution (List.map callback) (mapArrayRuntime execution callback) values

theorem mapListRuntime_eq (execution : Execution) (callback : α → β) (values : List α) :
    mapListRuntime execution callback values = values.map callback := by
  simp [mapListRuntime, onList, mapArrayRuntime_eq]

@[reducible] def mapList (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → β) (values : List α) : List β :=
  values.map callback

def filterListRuntime (execution : Execution) {α : Type inputLevel}
    (predicate : α → Bool) (values : List α) : List α :=
  onList execution (List.filter predicate) (filterArrayRuntime execution predicate) values

theorem filterListRuntime_eq (execution : Execution) (predicate : α → Bool) (values : List α) :
    filterListRuntime execution predicate values = values.filter predicate := by
  simp [filterListRuntime, onList, filterArrayRuntime_eq]

@[reducible] def filterList (execution : Execution) {α : Type inputLevel}
    (predicate : α → Bool) (values : List α) : List α :=
  values.filter predicate

def filterMapListRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → Option β) (values : List α) : List β :=
  onList execution (List.filterMap callback) (filterMapArrayRuntime execution callback) values

theorem filterMapListRuntime_eq (execution : Execution) (callback : α → Option β) (values : List α) :
    filterMapListRuntime execution callback values = values.filterMap callback := by
  simp [filterMapListRuntime, onList, filterMapArrayRuntime_eq]

@[reducible] def filterMapList (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → Option β) (values : List α) : List β :=
  values.filterMap callback

def flatMapListRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → List β) (values : List α) : List β :=
  onList execution (List.flatMap callback)
    (flatMapArrayRuntime execution (fun value => (callback value).toArray)) values

theorem flatMapListRuntime_eq (execution : Execution) (callback : α → List β) (values : List α) :
    flatMapListRuntime execution callback values = values.flatMap callback := by
  simp [flatMapListRuntime, onList, flatMapArrayRuntime_eq]

@[reducible] def flatMapList (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (callback : α → List β) (values : List α) : List β :=
  values.flatMap callback

def mapVectorRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    {length : Nat} (callback : α → β) (values : Vector α length) : Vector β length :=
  ⟨mapArrayRuntime execution callback values.toArray, by simp [mapArrayRuntime_eq]⟩

theorem mapVectorRuntime_eq (execution : Execution) (callback : α → β) (values : Vector α length) :
    mapVectorRuntime execution callback values = values.map callback := by
  apply Vector.toArray_inj.mp
  simp [mapVectorRuntime, mapArrayRuntime_eq]

@[reducible] def mapVector (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    {length : Nat} (callback : α → β) (values : Vector α length) : Vector β length :=
  values.map callback

def bindListRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (values : List α) (callback : α → List β) : List β :=
  flatMapListRuntime execution callback values

@[reducible] def bindList (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (values : List α) (callback : α → List β) : List β :=
  values.flatMap callback

def bindArrayRuntime (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (values : Array α) (callback : α → Array β) : Array β :=
  flatMapArrayRuntime execution callback values

@[reducible] def bindArray (execution : Execution) {α : Type inputLevel} {β : Type outputLevel}
    (values : Array α) (callback : α → Array β) : Array β :=
  values.flatMap callback

@[csimp] theorem mapArray_eq_runtime : @mapArray = @mapArrayRuntime := by
  funext execution α β callback values
  exact (mapArrayRuntime_eq execution callback values).symm

@[csimp] theorem filterArray_eq_runtime : @filterArray = @filterArrayRuntime := by
  funext execution α predicate values start stop
  exact (filterArrayRuntime_eq execution predicate values start stop).symm

@[csimp] theorem filterMapArray_eq_runtime : @filterMapArray = @filterMapArrayRuntime := by
  funext execution α β callback values start stop
  exact (filterMapArrayRuntime_eq execution callback values start stop).symm

@[csimp] theorem flatMapArray_eq_runtime : @flatMapArray = @flatMapArrayRuntime := by
  funext execution α β callback values
  exact (flatMapArrayRuntime_eq execution callback values).symm

@[csimp] theorem mapList_eq_runtime : @mapList = @mapListRuntime := by
  funext execution α β callback values
  exact (mapListRuntime_eq execution callback values).symm

@[csimp] theorem filterList_eq_runtime : @filterList = @filterListRuntime := by
  funext execution α predicate values
  exact (filterListRuntime_eq execution predicate values).symm

@[csimp] theorem filterMapList_eq_runtime : @filterMapList = @filterMapListRuntime := by
  funext execution α β callback values
  exact (filterMapListRuntime_eq execution callback values).symm

@[csimp] theorem flatMapList_eq_runtime : @flatMapList = @flatMapListRuntime := by
  funext execution α β callback values
  exact (flatMapListRuntime_eq execution callback values).symm

@[csimp] theorem mapVector_eq_runtime : @mapVector = @mapVectorRuntime := by
  funext execution α β length callback values
  exact (mapVectorRuntime_eq execution callback values).symm

@[csimp] theorem bindList_eq_runtime : @bindList = @bindListRuntime := by
  funext execution α β values callback
  exact (flatMapListRuntime_eq execution callback values).symm

@[csimp] theorem bindArray_eq_runtime : @bindArray = @bindArrayRuntime := by
  funext execution α β values callback
  exact (flatMapArrayRuntime_eq execution callback values).symm

end FutureProof.Collections

namespace List

def bind (values : List α) (callback : α → List β) : List β :=
  values.flatMap callback

end List

namespace Array

def bind (values : Array α) (callback : α → Array β) : Array β :=
  values.flatMap callback

end Array


namespace FutureProof

structure Reducer (element : Type u) where
  identity : element
  combine : element → element → element
  associative : ∀ first second third,
    combine (combine first second) third = combine first (combine second third)
  left_identity : ∀ value, combine identity value = value
  right_identity : ∀ value, combine value identity = value

namespace Reducer

@[inline] def reduce (reducer : Reducer element) (values : Array element) : element :=
  values.foldl reducer.combine reducer.identity

def scan (reducer : Reducer element) (values : Array element) : Array element :=
  (values.toList.scanl reducer.combine reducer.identity).toArray

theorem reduce_append (reducer : Reducer element) (first second : Array element) :
    reducer.reduce (first ++ second) = reducer.combine (reducer.reduce first) (reducer.reduce second) := by
  letI : Std.Associative reducer.combine := ⟨reducer.associative⟩
  unfold reduce
  rw [Array.foldl_append]
  simpa only [reducer.right_identity] using
    (Array.foldl_assoc (op := reducer.combine) (xs := second)
      (a₁ := first.foldl reducer.combine reducer.identity) (a₂ := reducer.identity))

theorem scanl_offset (reducer : Reducer element) (values : List element) (offset initial : element) :
    (values.scanl reducer.combine initial).map (reducer.combine offset) =
      values.scanl reducer.combine (reducer.combine offset initial) := by
  induction values generalizing initial with
  | nil => simp
  | cons head tail inductionHypothesis =>
      simp only [List.scanl_cons, List.map_cons, inductionHypothesis, reducer.associative]

theorem scan_append (reducer : Reducer element) (first second : Array element) :
    reducer.scan (first ++ second) =
      reducer.scan first ++ ((reducer.scan second).extract 1).map (reducer.combine (reducer.reduce first)) := by
  apply Array.toList_inj.mp
  simp only [scan, ← List.toArray_drop, Array.toList_append, List.toList_toArray, Array.toList_map]
  rw [List.scanl_append]
  have offset := reducer.scanl_offset second.toList (reducer.reduce first) reducer.identity
  simp only [reducer.right_identity] at offset
  rw [List.drop_one, List.map_tail, offset]
  simp [reduce, ← Array.foldl_toList]

end Reducer

namespace reducers

@[inline] def nat_sum : Reducer Nat := ⟨0, Nat.add, Nat.add_assoc, Nat.zero_add, Nat.add_zero⟩
def nat_product : Reducer Nat := ⟨1, Nat.mul, Nat.mul_assoc, Nat.one_mul, Nat.mul_one⟩
def int_sum : Reducer Int := ⟨0, Int.add, Int.add_assoc, Int.zero_add, Int.add_zero⟩
def int_product : Reducer Int := ⟨1, Int.mul, Int.mul_assoc, Int.one_mul, Int.mul_one⟩
def list_append : Reducer (List element) :=
  ⟨[], List.append, List.append_assoc, List.nil_append, List.append_nil⟩
def array_append : Reducer (Array element) :=
  ⟨#[], Array.append, (fun first second third => Array.append_assoc),
    (fun value => Array.empty_append), (fun value => Array.append_empty)⟩

end reducers

namespace Collections

def reduceChunks (depth minChunkSize : Nat) (combine : element → element → element)
    (reduceChunk : Array element → element) (values : Array element) : element :=
  match depth with
  | 0 => reduceChunk values
  | remaining + 1 =>
      if values.size < 2 * max 1 minChunkSize then reduceChunk values
      else
        let middle := values.size / 2
        let left := Task.spawn (fun token =>
          reduceChunks remaining minChunkSize combine reduceChunk (values.extract 0 middle))
        let right := reduceChunks remaining minChunkSize combine reduceChunk (values.extract middle values.size)
        combine left.get right

theorem reduceChunks_eq (depth minChunkSize : Nat) (combine : element → element → element)
    (reduceChunk : Array element → element)
    (appendLaw : ∀ first second, reduceChunk (first ++ second) = combine (reduceChunk first) (reduceChunk second))
    (values : Array element) :
    reduceChunks depth minChunkSize combine reduceChunk values = reduceChunk values := by
  induction depth generalizing values with
  | zero => rfl
  | succ remaining inductionHypothesis =>
      simp only [reduceChunks]
      split
      · rfl
      · simp only [Task.spawn, inductionHypothesis]
        rw [← appendLaw, Array.extract_append_extract]
        simp [Nat.div_le_self]

@[inline] def reduceTree (depth minChunkSize : Nat) (reducer : Reducer element)
    (values : Array element) : element :=
  reduceChunks depth minChunkSize reducer.combine reducer.reduce values

theorem reduceTree_eq (depth minChunkSize : Nat) (reducer : Reducer element)
    (values : Array element) : reduceTree depth minChunkSize reducer values = reducer.reduce values :=
  reduceChunks_eq depth minChunkSize reducer.combine reducer.reduce reducer.reduce_append values

def scanLeaf (reducer : Reducer element) (values : Array element) : element × Array element :=
  let prefixes := values.toList.scanl reducer.combine reducer.identity
  (prefixes.getLast List.scanl_ne_nil, prefixes.toArray)

theorem scanLeaf_eq (reducer : Reducer element) (values : Array element) :
    scanLeaf reducer values = (reducer.reduce values, reducer.scan values) := by
  simp [scanLeaf, Reducer.reduce, Reducer.scan, List.getLast_scanl, ← Array.foldl_toList]

end Collections
end FutureProof

namespace FutureProof.Collections

inductive ScanPlan (element : Type u) where
  | leaf (total : element) (prefixes : Array element)
  | branch (total : element) (left right : ScanPlan element)

def ScanPlan.total (plan : ScanPlan element) : element :=
  match plan with
  | .leaf total prefixes => total
  | .branch total left right => total

def buildScanPlan (depth minChunkSize : Nat) (reducer : Reducer element)
    (values : Array element) : ScanPlan element :=
  match depth with
  | 0 => let chunk := scanLeaf reducer values; .leaf chunk.1 chunk.2
  | remaining + 1 =>
      if values.size < 2 * max 1 minChunkSize then
        let chunk := scanLeaf reducer values
        .leaf chunk.1 chunk.2
      else
        let middle := values.size / 2
        let left := Task.spawn (fun token =>
          buildScanPlan remaining minChunkSize reducer (values.extract 0 middle))
        let right := buildScanPlan remaining minChunkSize reducer (values.extract middle values.size)
        .branch (reducer.combine left.get.total right.total) left.get right

theorem buildScanPlan_total (depth minChunkSize : Nat) (reducer : Reducer element)
    (values : Array element) : (buildScanPlan depth minChunkSize reducer values).total = reducer.reduce values := by
  induction depth generalizing values with
  | zero => simp [buildScanPlan, scanLeaf_eq, ScanPlan.total]
  | succ remaining inductionHypothesis =>
      simp only [buildScanPlan]
      split
      · simp [scanLeaf_eq, ScanPlan.total]
      · simp only [Task.spawn]
        change reducer.combine
          (buildScanPlan remaining minChunkSize reducer (values.extract 0 (values.size / 2))).total
          (buildScanPlan remaining minChunkSize reducer (values.extract (values.size / 2))).total = reducer.reduce values
        rw [inductionHypothesis, inductionHypothesis, ← reducer.reduce_append, Array.extract_append_extract]
        simp [Nat.div_le_self]

def scanFrom (reducer : Reducer element) (initial : element) (values : Array element) : Array element :=
  ((values.toList.scanl reducer.combine initial).tail).toArray

theorem scanFrom_offset (reducer : Reducer element) (initial : element) (values : Array element) :
    ((reducer.scan values).extract 1).map (reducer.combine initial) = scanFrom reducer initial values := by
  apply Array.toList_inj.mp
  simp only [Reducer.scan, ← List.toArray_drop, List.drop_one, Array.toList_map, List.toList_toArray,
    scanFrom, List.map_tail]
  rw [reducer.scanl_offset, reducer.right_identity]

theorem scanFrom_append (reducer : Reducer element) (initial : element) (first second : Array element) :
    scanFrom reducer initial (first ++ second) =
      scanFrom reducer initial first ++ scanFrom reducer (reducer.combine initial (reducer.reduce first)) second := by
  letI : Std.Associative reducer.combine := ⟨reducer.associative⟩
  have accumulated : first.toList.foldl reducer.combine initial = reducer.combine initial (reducer.reduce first) := by
    simpa only [reducer.right_identity, Reducer.reduce, ← Array.foldl_toList] using
      (List.foldl_assoc (op := reducer.combine) (l := first.toList) (a₁ := initial) (a₂ := reducer.identity))
  apply Array.toList_inj.mp
  simp only [scanFrom, Array.toList_append, List.toList_toArray, List.scanl_append, accumulated]
  cases first.toList with
  | nil => simp
  | cons head tail => simp only [List.scanl_cons, List.tail_cons, List.cons_append]

def shiftPrefixes (reducer : Reducer element) (initial : element) (prefixes : Array element) : Array element :=
  (prefixes.extract 1).map (reducer.combine initial)

def shiftPrefixesRuntime (reducer : Reducer element) (initial : element) (prefixes : Array element) : Array element :=
  (prefixes.toList.tail.map (reducer.combine initial)).toArray

theorem shiftPrefixesRuntime_eq (reducer : Reducer element) (initial : element) (prefixes : Array element) :
    shiftPrefixesRuntime reducer initial prefixes = shiftPrefixes reducer initial prefixes := by
  rcases prefixes with ⟨entries⟩
  cases entries with
  | nil => simp [shiftPrefixesRuntime, shiftPrefixes]
  | cons head tail => simp [shiftPrefixesRuntime, shiftPrefixes]

@[csimp] theorem shiftPrefixes_eq_runtime : @shiftPrefixes = @shiftPrefixesRuntime := by
  funext element reducer initial prefixes
  exact (shiftPrefixesRuntime_eq reducer initial prefixes).symm

def renderScanPlan (reducer : Reducer element) (initial : element) (plan : ScanPlan element) : Array element :=
  match plan with
  | .leaf total prefixes => shiftPrefixes reducer initial prefixes
  | .branch total first second =>
      let left := Task.spawn (fun token => renderScanPlan reducer initial first)
      let right := renderScanPlan reducer (reducer.combine initial first.total) second
      left.get ++ right

theorem renderScanPlan_eq (depth minChunkSize : Nat) (reducer : Reducer element)
    (initial : element) (values : Array element) :
    renderScanPlan reducer initial (buildScanPlan depth minChunkSize reducer values) =
      scanFrom reducer initial values := by
  induction depth generalizing values initial with
  | zero => simp only [buildScanPlan, scanLeaf_eq, renderScanPlan, shiftPrefixes, scanFrom_offset]
  | succ remaining inductionHypothesis =>
      simp only [buildScanPlan]
      split
      · simp only [scanLeaf_eq, renderScanPlan, shiftPrefixes, scanFrom_offset]
      · simp only [Task.spawn, renderScanPlan, buildScanPlan_total, inductionHypothesis]
        rw [← scanFrom_append, Array.extract_append_extract]
        simp [Nat.div_le_self]

def renderScanRoot (reducer : Reducer element) (plan : ScanPlan element) : Array element :=
  match plan with
  | .leaf total prefixes => prefixes.extract 1
  | .branch total first second =>
      let left := Task.spawn (fun token => renderScanRoot reducer first)
      let right := renderScanPlan reducer first.total second
      left.get ++ right

theorem renderScanRoot_eq (reducer : Reducer element) (plan : ScanPlan element) :
    renderScanRoot reducer plan = renderScanPlan reducer reducer.identity plan := by
  have neutral : reducer.combine reducer.identity = id := funext reducer.left_identity
  induction plan with
  | leaf total prefixes => simp [renderScanRoot, renderScanPlan, shiftPrefixes, neutral]
  | branch total first second firstHypothesis secondHypothesis =>
      simp only [renderScanRoot, renderScanPlan, Task.spawn, firstHypothesis, reducer.left_identity]

def scanTree (depth minChunkSize : Nat) (reducer : Reducer element)
    (values : Array element) : element × Array element :=
  let plan := buildScanPlan depth minChunkSize reducer values
  (plan.total, #[reducer.identity] ++ renderScanRoot reducer plan)

theorem scanTree_eq (depth minChunkSize : Nat) (reducer : Reducer element)
    (values : Array element) :
    scanTree depth minChunkSize reducer values = (reducer.reduce values, reducer.scan values) := by
  simp only [scanTree, buildScanPlan_total, renderScanRoot_eq, renderScanPlan_eq]
  congr 1
  apply Array.toList_inj.mp
  simp only [Array.toList_append, scanFrom, List.toList_toArray, Reducer.scan,
    List.singleton_append]
  cases values.toList with
  | nil => simp
  | cons head tail => simp

end FutureProof.Collections

namespace List

@[inline] def reduce (values : List element) (reducer : FutureProof.Reducer element) : element :=
  values.foldl reducer.combine reducer.identity

def scan (values : List element) (reducer : FutureProof.Reducer element) : List element :=
  values.scanl reducer.combine reducer.identity

end List

namespace Array

@[inline] def reduce (values : Array element) (reducer : FutureProof.Reducer element) : element :=
  reducer.reduce values

def scan (values : Array element) (reducer : FutureProof.Reducer element) : Array element :=
  reducer.scan values

end Array

namespace Vector

@[inline] def reduce (values : Vector element length) (reducer : FutureProof.Reducer element) : element :=
  values.toArray.reduce reducer

def scan (values : Vector element length) (reducer : FutureProof.Reducer element) : Vector element (length + 1) :=
  ⟨values.toArray.scan reducer, by simp [Array.scan, FutureProof.Reducer.scan]⟩

end Vector

namespace FutureProof.Collections

@[inline] def reduceArrayRuntime (execution : Execution) {element : Type u}
    (values : Array element) (reducer : Reducer element) : element :=
  reduceTree execution.depth execution.minChunkSize reducer values

@[reducible] def reduceArray (execution : Execution) {element : Type u}
    (values : Array element) (reducer : Reducer element) : element :=
  values.reduce reducer

theorem reduceArrayRuntime_eq (execution : Execution) (values : Array element) (reducer : Reducer element) :
    reduceArrayRuntime execution values reducer = values.reduce reducer :=
  reduceTree_eq execution.depth execution.minChunkSize reducer values

def scanArrayRuntime (execution : Execution) {element : Type u}
    (values : Array element) (reducer : Reducer element) : Array element :=
  if execution.workers < 2 ∨ values.size < 2 * max 1 execution.minChunkSize then values.scan reducer
  else (scanTree execution.depth execution.minChunkSize reducer values).2

@[reducible] def scanArray (execution : Execution) {element : Type u}
    (values : Array element) (reducer : Reducer element) : Array element :=
  values.scan reducer

theorem scanArrayRuntime_eq (execution : Execution) (values : Array element) (reducer : Reducer element) :
    scanArrayRuntime execution values reducer = values.scan reducer := by
  simp [scanArrayRuntime, scanTree_eq, Array.scan]

@[inline] def reduceListRuntime (execution : Execution) {element : Type u}
    (values : List element) (reducer : Reducer element) : element :=
  if execution.workers < 2 ∨ values.length < 2 * max 1 execution.minChunkSize then values.reduce reducer
  else reduceArrayRuntime execution values.toArray reducer

@[reducible] def reduceList (execution : Execution) {element : Type u}
    (values : List element) (reducer : Reducer element) : element :=
  values.reduce reducer

theorem reduceListRuntime_eq (execution : Execution) (values : List element) (reducer : Reducer element) :
    reduceListRuntime execution values reducer = values.reduce reducer := by
  simp [reduceListRuntime, reduceArrayRuntime_eq, Array.reduce, Reducer.reduce, List.reduce]

def scanListRuntime (execution : Execution) {element : Type u}
    (values : List element) (reducer : Reducer element) : List element :=
  if execution.workers < 2 ∨ values.length < 2 * max 1 execution.minChunkSize then values.scan reducer
  else (scanArrayRuntime execution values.toArray reducer).toList

@[reducible] def scanList (execution : Execution) {element : Type u}
    (values : List element) (reducer : Reducer element) : List element :=
  values.scan reducer

theorem scanListRuntime_eq (execution : Execution) (values : List element) (reducer : Reducer element) :
    scanListRuntime execution values reducer = values.scan reducer := by
  simp [scanListRuntime, scanArrayRuntime_eq, Array.scan, Reducer.scan, List.scan]

@[inline] def reduceVectorRuntime (execution : Execution) {element : Type u} {length : Nat}
    (values : Vector element length) (reducer : Reducer element) : element :=
  reduceArrayRuntime execution values.toArray reducer

@[reducible] def reduceVector (execution : Execution) {element : Type u} {length : Nat}
    (values : Vector element length) (reducer : Reducer element) : element :=
  values.reduce reducer

theorem reduceVectorRuntime_eq (execution : Execution) (values : Vector element length)
    (reducer : Reducer element) : reduceVectorRuntime execution values reducer = values.reduce reducer :=
  reduceArrayRuntime_eq execution values.toArray reducer

def scanVectorRuntime (execution : Execution) {element : Type u} {length : Nat}
    (values : Vector element length) (reducer : Reducer element) : Vector element (length + 1) :=
  ⟨scanArrayRuntime execution values.toArray reducer, by
    rw [scanArrayRuntime_eq]
    simp [Array.scan, Reducer.scan]⟩

@[reducible] def scanVector (execution : Execution) {element : Type u} {length : Nat}
    (values : Vector element length) (reducer : Reducer element) : Vector element (length + 1) :=
  values.scan reducer

theorem scanVectorRuntime_eq (execution : Execution) (values : Vector element length)
    (reducer : Reducer element) : scanVectorRuntime execution values reducer = values.scan reducer := by
  apply Vector.toArray_inj.mp
  simp [scanVectorRuntime, Vector.scan, scanArrayRuntime_eq]

@[csimp] theorem reduceArray_eq_runtime : @reduceArray = @reduceArrayRuntime := by
  funext execution element values reducer
  exact (reduceArrayRuntime_eq execution values reducer).symm

@[csimp] theorem scanArray_eq_runtime : @scanArray = @scanArrayRuntime := by
  funext execution element values reducer
  exact (scanArrayRuntime_eq execution values reducer).symm

@[csimp] theorem reduceList_eq_runtime : @reduceList = @reduceListRuntime := by
  funext execution element values reducer
  exact (reduceListRuntime_eq execution values reducer).symm

@[csimp] theorem scanList_eq_runtime : @scanList = @scanListRuntime := by
  funext execution element values reducer
  exact (scanListRuntime_eq execution values reducer).symm

@[csimp] theorem reduceVector_eq_runtime : @reduceVector = @reduceVectorRuntime := by
  funext execution element length values reducer
  exact (reduceVectorRuntime_eq execution values reducer).symm

@[csimp] theorem scanVector_eq_runtime : @scanVector = @scanVectorRuntime := by
  funext execution element length values reducer
  exact (scanVectorRuntime_eq execution values reducer).symm

end FutureProof.Collections

namespace FutureProof.Collections

def sourceOperation (name : Lean.Name) : Option Lean.Name :=
  match name with
  | ``mapList => some ``List.map
  | ``filterList => some ``List.filter
  | ``filterMapList => some ``List.filterMap
  | ``flatMapList => some ``List.flatMap
  | ``bindList => some ``List.bind
  | ``mapArray => some ``Array.map
  | ``filterArray => some ``Array.filter
  | ``filterMapArray => some ``Array.filterMap
  | ``flatMapArray => some ``Array.flatMap
  | ``bindArray => some ``Array.bind
  | ``mapVector => some ``Vector.map
  | ``reduceList => some ``List.reduce
  | ``scanList => some ``List.scan
  | ``reduceArray => some ``Array.reduce
  | ``scanArray => some ``Array.scan
  | ``reduceVector => some ``Vector.reduce
  | ``scanVector => some ``Vector.scan
  | other => none

partial def sourceExpression (value : Lean.Expr) : Lean.Expr :=
  value.replace fun expression => do
    let .const name levels := expression.getAppFn | none
    let some original := sourceOperation name | none
    let arguments := expression.getAppArgs
    if arguments.isEmpty then none
    else some (Lean.mkAppN (Lean.mkConst original levels)
      ((arguments.extract 1 arguments.size).map sourceExpression))

end FutureProof.Collections
