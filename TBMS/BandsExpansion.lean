import TBMS.BandsCopy
import TBMS.BandsThreshold
import TBMS.BandsSubtraction

/-! Assembly of the complete indexed native successor and the BMS expansion
from the source input's bad row, cutoffs, and subtraction coefficients. -/
namespace TBMS.Bands

open TBMS.Native YesMetaZFC.BMS

private theorem mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, h x (.head _), ih (fun y hy => h y (.tail x hy))]

theorem copiedBlock_eq (p : Expr) (d : SuccessorData) (w : Nat)
    (cuts : Nat → Vertical) (off : d.offset ≠ [])
    (lookup : ∀ i < p.columns.length - d.root, d.thresholds[d.root+i]? = some (some (cuts i))) :
    copiedBlock p d w = some ((p.columns.drop d.root).mapIdx
      (fun i c => copyColumn c d.offset (cuts i) w)) := by
  rcases d with ⟨r,offset,ts⟩
  let cs := p.columns
  let g (i : Nat) := copyColumn (cs[r+i]?.getD .nil) offset (cuts i) w
  let f (i : Nat) : Option Column := do
    let c ← cs[r+i]?
    if offset.isEmpty then return c
    let a ← (← ts[r+i]?)
    return copyColumn c offset a w
  change (List.range (cs.length-r)).mapM f = _
  have run := mapM_some (List.range (cs.length-r)) f g (by
    intro i hi
    have h := List.mem_range.mp hi
    have bound : r+i < cs.length := by omega
    have cut := lookup i h
    change ts[r+i]? = some (some (cuts i)) at cut
    have nonempty : offset.isEmpty = false := List.isEmpty_eq_false_iff.mpr off
    simp [f, g, nonempty, cut, List.getElem?_eq_getElem bound])
  rw [run]
  congr 1
  apply List.ext_getElem (by simp [cs])
  intro i hi _
  have h : i < cs.length-r := by simpa using hi
  have bound : r+i < cs.length := by omega
  simp [g, cs, List.getElem?_eq_getElem bound]

private theorem columns_fold (cs : List Column) (p : Expr) :
    (cs.foldl Expr.snoc p).columns = p.columns ++ cs := by
  induction cs generalizing p with
  | nil => simp
  | cons c cs ih => simp [ih, Expr.columns]

theorem assembledBlocks (p : Expr) (d : SuccessorData) (cuts : Nat → Vertical) (off : d.offset ≠ [])
    (lookup : ∀ i < p.columns.length - d.root, d.thresholds[d.root+i]? = some (some (cuts i)))
    (n : Nat) : ∃ y, appendBlocks p d n = some y ∧ y.columns = p.columns ++
      (List.range n).flatMap (fun k => (p.columns.drop d.root).mapIdx
        (fun i c => copyColumn c d.offset (cuts i) (k+1))) := by
  induction n with
  | zero => exact ⟨_,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    refine ⟨((p.columns.drop d.root).mapIdx
      (fun i c => copyColumn c d.offset (cuts i) (n+1))).foldl Expr.snoc x,
      by simp [appendBlocks, hx, appendBlock, copiedBlock_eq p d _ cuts off lookup], ?_⟩
    simp [columns_fold, he, List.range_succ, List.append_assoc]

/-- All assumptions here concern only the original input, its computed
root/cutoffs and its stored values. The conclusion identifies every column
of every actual indexed child, with its implicit zeros padded on the grid. -/
theorem sampled_expandSuccessor (M : HeightModel) (starts : List Ordinal)
    (p : Expr) (last : Column) (d : SuccessorData) (input : successorData p last = some d)
    (bad : Nat) (cuts : Nat → Vertical) (rootLt : d.root < p.columns.length)
    (off : d.offset ≠ []) (ho : Admitted M d.offset)
    (hc : ∀ c ∈ p.columns.drop d.root, Admitted M c.entries)
    (ht : ∀ i h, h ∈ cuts i → M.admits h)
    (lookup : ∀ i < p.columns.length-d.root, d.thresholds[d.root+i]? = some (some (cuts i)))
    (maximal : maximalParentRow (bandMatrix M starts (p.snoc last).columns) = some bad)
    (rootEdge : parent bad (bandMatrix M starts (p.snoc last).columns) p.columns.length = some d.root)
    (active : ∀ i < p.columns.length-d.root, ∀ j (hj : j < starts.length),
      starts[j] < wordHeight M (cuts i) ↔
      ascending (bandMatrix M starts (p.snoc last).columns) bad d.root i j = true)
    (delta : ∀ i < p.columns.length-d.root, ∀ j (hj : j < starts.length),
      starts[j] < wordHeight M (cuts i) → profile M d.offset starts[j] =
      profile M last.entries starts[j] - profile M p.columns[d.root].entries starts[j]) (n : Nat) :
    ∃ y, expandSuccessor p last n = some y ∧
      bandMatrix M starts y.columns = expandRaw (bandMatrix M starts (p.snoc last).columns) n := by
  let old := bandMatrix M starts (p.snoc last).columns
  let block := bandMatrix M starts (p.columns.drop d.root)
  let good := (bandMatrix M starts p.columns).take d.root
  let bcopy (w : Nat) := copyBlock old block bad d.root w (sampled M starts last)
  have head : (p.columns.drop d.root).head? = some p.columns[d.root] := by
    simp [List.head?_drop, rootLt]
  have copies (w : Nat) : bandMatrix M starts ((p.columns.drop d.root).mapIdx
      (fun i c => copyColumn c d.offset (cuts i) w)) = bcopy w :=
    sample_copyBlock M starts _ _ p.columns[d.root] last head bad d.root w _ cuts hc ho ht
      (by simpa using active) (by simpa using delta)
  have length : old.length = p.columns.length + 1 := by simp [old, bandMatrix, Expr.columns]
  have tail : old[p.columns.length]?.getD [] = sampled M starts last := by simp [old, bandMatrix, Expr.columns]
  have prefixGood : old.take d.root = good := by
    simp [old, good, bandMatrix, Expr.columns, List.take_append_of_le_length, rootLt.le]
  have body : slice old d.root (p.columns.length-d.root) = block := by
    simp [slice, old, block, bandMatrix, Expr.columns, List.drop_append_of_le_length, rootLt.le,
      ← List.map_drop]
  have equation : expandRaw old n = good ++ (List.range (n+1)).flatMap bcopy := by
    unfold expandRaw
    rw [length]
    change (match maximalParentRow old with | none => _ | some _ => _) = _
    change maximalParentRow old = some bad at maximal
    change parent bad old p.columns.length = some d.root at rootEdge
    simp only [maximal, rootEdge, prefixGood, body, tail, bcopy]
  have initial : good ++ bcopy 0 = bandMatrix M starts p.columns := by
    simp only [bcopy, ExpansionContext.copyBlock_zero, block, good, bandMatrix, List.map_drop,
      List.take_append_drop]
  obtain ⟨y,hy,cols⟩ := assembledBlocks p d cuts off lookup n
  refine ⟨y, by simp [expandSuccessor, input, hy], ?_⟩
  change _ = expandRaw old n
  rw [equation, cols]
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ← List.append_assoc, initial]
  simp only [bandMatrix, List.map_append, List.map_flatMap]
  exact congrArg (fun f => (bandMatrix M starts p.columns) ++ (List.range n).flatMap f)
    (funext (fun w => copies (w+1)))

end TBMS.Bands
