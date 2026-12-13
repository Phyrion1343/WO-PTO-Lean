import Std

/-!
Finite transfinite Bashicu matrices and their original indexed expansion.
The algorithm follows `tbms-y/reference/TBM.ts` and the `FS` branch of
`FS_default_LNZ_variant` in `notation_utils.ts`. Snoc constructors expose the
final stored height as a structural subterm. An undefined lookup on malformed
input is represented by `none`.
-/
namespace TBMS.Native

mutual
  inductive Expr where
    | nil
    | snoc (init : Expr) (last : Column)
    deriving Repr, DecidableEq, Inhabited

  inductive Column where
    | nil
    | snoc (init : Column) (value : Nat) (height : Expr)
    deriving Repr, DecidableEq, Inhabited
end

abbrev Entry := Nat × Expr
abbrev Vertical := List Expr
abbrev Addr := Nat × Nat

def Expr.columns : Expr → List Column
  | .nil => []
  | .snoc xs x => xs.columns ++ [x]

def Column.entries : Column → List Entry
  | .nil => []
  | .snoc xs v h => xs.entries ++ [(v, h)]

def Expr.ofColumns : List Column → Expr := List.foldl Expr.snoc .nil

def Expr.append (p : Expr) : Expr → Expr
  | .nil => p
  | .snoc xs c => .snoc (p.append xs) c

@[simp] theorem Expr.append_nil (p : Expr) : p.append .nil = p := rfl

@[simp] theorem Expr.append_snoc (p xs : Expr) (c : Column) :
    p.append (xs.snoc c) = (p.append xs).snoc c := rfl

theorem Expr.foldl_columns (p xs : Expr) : xs.columns.foldl Expr.snoc p = p.append xs := by
  cases xs with
  | nil => rfl
  | snoc xs c => simp [columns, List.foldl_append, foldl_columns p xs]

def Column.ofEntries : List Entry → Column :=
  List.foldl (fun col e => col.snoc e.1 e.2) .nil

def one : Expr := .snoc .nil .nil

def liftHeight (h : Expr) : Expr := .snoc one (.snoc .nil 1 h)

def tower : Nat → Expr
  | 0 => one
  | n+1 => liftHeight (tower n)

def isOne : Expr → Bool
  | .snoc .nil .nil => true
  | _ => false

def lexRun : List (α → Ordering) → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | f :: fs, b :: bs =>
    match f b with
    | .eq => lexRun fs bs
    | d => d

-- The comparator lists are the columns, entries and heights of the first
-- argument, traversed from left to right by each nested lexicographic comparison.
mutual
  def Expr.comparators : Expr → List (Column → Ordering)
    | .nil => []
    | .snoc xs c => xs.comparators ++ [fun d => lexRun c.comparators d.entries]

  def Column.comparators : Column → List (Entry → Ordering)
    | .nil => []
    | .snoc xs v h => xs.comparators ++ [fun (w, k) =>
      match compare v w with
      | .eq => lexRun h.comparators k.columns
      | d => d]
end

def cmp (a b : Expr) : Ordering := lexRun a.comparators b.columns

def verticalCmp (a b : Vertical) : Ordering := lexRun (a.map cmp) b

def verticalAdd (a b : Vertical) : Vertical :=
  match b with
  | [] => a
  | h :: _ => (a.reverse.dropWhile (fun x => cmp x h == .lt)).reverse ++ b

def columnVerticals (c : Column) : List Vertical :=
  c.entries.foldl (fun vs e =>
    vs ++ [verticalAdd (vs.getLast?.getD []) [e.2]]) []

def indexAfter (vs : List Vertical) (pos : Vertical) : Nat :=
  vs.findIdx (fun v => verticalCmp v pos == .gt)

def verticalParent (pos : Vertical) (ps : List Addr) (vs : List Vertical) : Option Addr :=
  ps[vs.findIdx (fun v => verticalCmp v pos != .lt)]?

def before (vs : List Vertical) : Nat → Vertical
  | 0 => []
  | j+1 => vs[j]?.getD []

def previous : Nat → Option Nat
  | 0 => none
  | i+1 => some i

-- The first candidate is a previous column. Every unsuccessful search jumps
-- strictly to its left, so at most i candidates can be visited in column i.
def seekParent (cols : List Column) (vs : List (List Vertical))
    (ps : List (List Addr)) (j value : Nat) (pos : Vertical) :
    Nat → Option Nat → Option Addr
  | 0, _ | _, none => none
  | fuel+1, some p => do
    let es := (← cols[p]?).entries
    if es.isEmpty then
      if 0 < value then return (p, 0) else none
    else
      let vp ← vs[p]?
      let jp := if j = 0 then 0 else indexAfter vp pos
      match es[jp]? with
      | none => return (p, jp)
      | some e =>
        if e.1 < value then return (p, jp)
        let next := if j = 0 then previous p else
          (ps[p]? >>= fun pp => verticalParent pos pp vp).map Prod.fst
        seekParent cols vs ps j value pos fuel next

def parentRow (cols : List Column) (vs : List (List Vertical)) (ps : List (List Addr))
    (i : Nat) (vi : List Vertical) (j : Nat) (candidate : Option Nat) :
    List Entry → List Addr
  | [] => []
  | e :: es =>
    match seekParent cols vs ps j e.1 (before vi j) i candidate with
    | none => []
    | some a => a :: parentRow cols vs ps i vi (j+1) (some a.1) es

def parentRows (cols : List Column) (vs : List (List Vertical)) : Nat → List (List Addr)
  | 0 => []
  | i+1 =>
    let ps := parentRows cols vs i
    let c := cols[i]?.getD .nil
    ps ++ [parentRow cols vs ps i (vs[i]?.getD []) 0 (previous i) c.entries]

def parents (cols : List Column) (vs : List (List Vertical)) : List (List Addr) :=
  parentRows cols vs cols.length

def columnSub (a b : Column) : List Entry := Id.run do
  let va := columnVerticals a
  let vb := columnVerticals b
  let mut off := []
  for (e, j) in a.entries.zipIdx do
    let jp := indexAfter vb (before va j)
    let delta := e.1 - ((b.entries[jp]?).map Prod.fst).getD 0
    if delta = 0 then break
    off := off ++ [(delta, e.2)]
  return off

def firstCrossing (r : Nat) (thresholds : List (Option Vertical)) (pos : Vertical) :
    List Vertical → List Addr → Option (Option Vertical)
  | [], _ => some none
  | _ :: _, [] => none
  | top :: rest, (p, _) :: as => do
    if p < r then return some pos
    let cutoff ← (← thresholds[p]?)
    if verticalCmp pos cutoff != .lt then return some pos
    if verticalCmp top cutoff != .lt then return some cutoff
    firstCrossing r thresholds top rest as

def thresholdRow (r i : Nat) (b : Vertical) (thresholds : List (Option Vertical))
    (vi : List Vertical) (as : List Addr) : Option (Option Vertical) :=
  if i < r then some (some [])
  else if i = r then some (some b)
  else (firstCrossing r thresholds [] vi as).map (fun found => found.or vi.getLast?)

def thresholdRows (vs : List (List Vertical)) (ps : List (List Addr))
    (r : Nat) (b : Vertical) : Nat → Option (List (Option Vertical))
  | 0 => some []
  | i+1 => do
    let thresholds ← thresholdRows vs ps r b i
    let value ← thresholdRow r i b thresholds (vs[i]?.getD []) (ps[i]?.getD [])
    return thresholds ++ [value]

-- The TypeScript fallback V[i][V[i].length - 1] is undefined on an
-- empty column. Keep it distinct from the valid empty vertical.
def ascensionThreshold (vs : List (List Vertical)) (ps : List (List Addr))
    (r : Nat) (b : Vertical) : Option (List (Option Vertical)) :=
  thresholdRows vs ps r b vs.length

def columnAdd : List Entry → List Entry → List Entry
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs =>
    match cmp a.2 b.2 with
    | .lt => (a.1 + b.1, a.2) :: columnAdd as (b :: bs)
    | .eq => (a.1 + b.1, b.2) :: columnAdd as bs
    | .gt => (a.1 + b.1, b.2) :: columnAdd (a :: as) bs
termination_by as bs => as.length + bs.length

def columnTruncate : List Entry → Vertical → List Entry
  | [], _ | _, [] => []
  | a :: as, h :: hs =>
    match cmp a.2 h with
    | .lt => a :: columnTruncate as (h :: hs)
    | .eq => (a.1, h) :: columnTruncate as hs
    | .gt => (a.1, h) :: columnTruncate (a :: as) hs
termination_by as bs => as.length + bs.length

def copyColumn (c : Column) (off : List Entry) (a : Vertical) (w : Nat) : Column :=
  let scaled := (columnTruncate off a).map (fun e => (e.1 * w, e.2))
  Column.ofEntries (columnAdd c.entries scaled)

structure SuccessorData where
  root : Nat
  offset : List Entry
  thresholds : List (Option Vertical)

def successorData (init : Expr) (last : Column) : Option SuccessorData := do
  let cols := init.columns ++ [last]
  let n := init.columns.length
  let vs := cols.map columnVerticals
  let ps := parents cols vs
  let lastIndex := last.entries.length - 1
  let (r, _) ← (← ps[n]?)[lastIndex]?
  let b := before (← vs[n]?) lastIndex
  let off := columnSub last (← cols[r]?)
  let thresholds ← ascensionThreshold vs ps r b
  return ⟨r, off, thresholds⟩

def copiedBlock (init : Expr) (data : SuccessorData) (w : Nat) :
    Option (List Column) := do
  let ⟨r, off, thresholds⟩ := data
  let cols := init.columns
  let n := cols.length
  (List.range (n-r)).mapM fun i => do
    let c ← cols[r+i]?
    if off.isEmpty then return c
    else
      let a ← (← thresholds[r+i]?)
      return copyColumn c off a w

def appendBlock (init : Expr) (data : SuccessorData) (w : Nat)
    (out : Expr) : Option Expr :=
  (copiedBlock init data w).map (List.foldl Expr.snoc out ·)

def appendBlocks (init : Expr) (data : SuccessorData) : Nat → Option Expr
  | 0 => some init
  | k+1 => appendBlocks init data k >>= appendBlock init data (k+1)

def expandSuccessor (init : Expr) (last : Column) (index : Nat) : Option Expr :=
  successorData init last >>= (fun data => appendBlocks init data index)

theorem expandSuccessor_zero_eq {init : Expr} {last : Column} {b : Expr}
    (h : expandSuccessor init last 0 = some b) : b = init := by
  unfold expandSuccessor at h
  cases hs : successorData init last with
  | none => simp [hs] at h
  | some data =>
    simpa [hs, appendBlocks] using h.symm

/-- Consecutive successful successor expansions differ by appending one
physical block. The shorter expansion is already defined if the longer is. -/
theorem expandSuccessor_succ_prefix {init : Expr} {last : Column} {n : Nat} {b : Expr}
    (h : expandSuccessor init last (n+1) = some b) :
    ∃ (a : Expr) (cs : List Column), expandSuccessor init last n = some a ∧ b = cs.foldl Expr.snoc a := by
  cases hs : successorData init last with
  | none => simp [expandSuccessor, hs] at h
  | some data =>
    cases ha : appendBlocks init data n with
    | none => simp [expandSuccessor, appendBlocks, hs, ha] at h
    | some a =>
      cases hc : copiedBlock init data (n+1) with
      | none => simp [expandSuccessor, appendBlocks, appendBlock, hs, ha, hc] at h
      | some cs =>
        refine ⟨a, cs, by simp [expandSuccessor, hs, ha], ?_⟩
        simpa [expandSuccessor, appendBlocks, appendBlock, hs, ha, hc] using h.symm

/-- Nonempty components in reverse order, each given by its prefix and final column. -/
def Expr.componentsRev : Expr → List (Expr × Column)
  | .nil => []
  | .snoc xs .nil => (.nil, .nil) :: xs.componentsRev
  | .snoc xs c@(.snoc ..) =>
    match xs.componentsRev with
    | [] => [(.nil, c)]
    | (p, d) :: ss => (.snoc p d, c) :: ss

/-- Split before each physical zero column, retaining that zero in its component. -/
def toVertical (x : Expr) : Vertical :=
  x.componentsRev.reverse.map (fun (p, c) => p.snoc c)

def replaceHeight (init : Expr) (c : Column) (v : Nat) (newHeight : Expr) : Expr :=
  .snoc init ((toVertical newHeight).foldl (fun acc h => acc.snoc v h) c)

/-- The original FS, including its harmless API value at the empty expression. -/
def fs : Expr → Nat → Option Expr
  | .nil, _ => some .nil
  | .snoc init .nil, _ => some init
  | .snoc init (.snoc c v h), index =>
    if isOne h then expandSuccessor init (.snoc c v h) index
    else (fs h index).map (replaceHeight init c v)

inductive Node where
  | finite (x : Expr)
  | limit
  deriving Repr, DecidableEq

/-- Child-first original expansion. The empty expression has no children. -/
inductive Step : Node → Node → Prop where
  | limit (n : Nat) : Step (.finite (tower n)) .limit
  | finite (a b : Expr) (n : Nat) (nonempty : a ≠ .nil) (h : fs a n = some b) :
      Step (.finite b) (.finite a)

@[simp] theorem fs_tower_succ_zero (n : Nat) : fs (tower (n+1)) 0 = some (tower n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (fs (tower (n+1)) 0).map (replaceHeight one .nil 1) = _
    rw [ih]
    cases n <;> rfl

def zeros : Nat → Expr
  | 0 => .nil
  | n+1 => .snoc (zeros n) .nil

@[simp] theorem fs_tower_one (n : Nat) : fs (tower 1) n = some (zeros (n+1)) := by
  let data : SuccessorData := ⟨0, [(1, one)], [some [], some []]⟩
  change appendBlocks one data n = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [appendBlocks, ih]
    change some ((zeros (n+1)).snoc (copyColumn .nil [(1, one)] [] (n+1))) = _
    simp [copyColumn, columnTruncate, columnAdd, Column.entries, Column.ofEntries, zeros]

theorem fs_tower_defined (k n : Nat) : ∃ x, fs (tower k) n = some x := by
  cases k with
  | zero => exact ⟨_, rfl⟩
  | succ k =>
    cases k with
    | zero => exact ⟨_, fs_tower_one n⟩
    | succ k =>
      obtain ⟨x, hx⟩ := fs_tower_defined (k+1) n
      exact ⟨_, congrArg (Option.map (replaceHeight one .nil 1)) hx⟩

theorem acc_zeros (n : Nat) : Acc Step (.finite (zeros n)) := by
  induction n with
  | zero =>
    constructor
    intro y hy
    cases hy with
    | finite _ _ _ hne _ => exact False.elim (hne rfl)
  | succ n ih =>
    constructor
    intro y hy
    cases hy with
    | finite _ b _ _ hab =>
      obtain rfl : zeros n = b := Option.some.inj hab
      exact ih

theorem acc_tower_one : Acc Step (.finite (tower 1)) := by
  constructor
  intro y hy
  cases hy with
  | finite _ b n _ hab =>
    rw [fs_tower_one] at hab
    obtain rfl := Option.some.inj hab
    exact acc_zeros _

end TBMS.Native
