import TBMS.ReflectionIsolation

/-! Copied single-zero components in the original successor algorithm.
If a zero bad root remains zero, every mask in its copied block vanishes.
Otherwise no appended column is empty. -/
namespace TBMS.Native

open Relation

private theorem append_one_zero (p : Expr) : Expr.nil.append p = p := by
  cases p with
  | nil => rfl
  | snoc p c => exact congrArg (fun q => q.snoc c) (append_one_zero p)

private theorem recover (c : Column) : Column.ofEntries c.entries = c := by
  cases c with
  | nil => rfl
  | snoc c v h =>
    change ((c.entries ++ [(v,h)]).foldl _ _) = _
    rw [List.foldl_append]
    exact congrArg (fun a => a.snoc v h) (recover c)

private theorem fold_live (es : List Entry) (c : Column) (hc : c ≠ .nil) :
    es.foldl (fun q e => q.snoc e.1 e.2) c ≠ .nil := by
  induction es generalizing c with
  | nil => exact hc
  | cons a es ih => exact ih _ (by simp)

private theorem ofEntries_live {xs : List Entry} (ne : xs ≠ []) : Column.ofEntries xs ≠ .nil := by
  cases xs with
  | nil => contradiction
  | cons a es => exact fold_live es _ (by simp)

private theorem add_live {xs ys : List Entry} (hne : xs ≠ [] ∨ ys ≠ []) : columnAdd xs ys ≠ [] := by
  cases xs with
  | nil => simpa [columnAdd] using hne
  | cons a xs =>
    cases ys with
    | nil => simp [columnAdd]
    | cons b ys => rw [columnAdd]; split <;> simp

private theorem copy_live {c : Column} {off : List Entry} {cut : Vertical} (w : Nat)
    (live : c ≠ .nil ∨ (off ≠ [] ∧ cut ≠ [])) : copyColumn c off cut w ≠ .nil := by
  apply ofEntries_live
  apply add_live
  rcases live with lc | ⟨lo,lt⟩
  · left
    cases c <;> simp_all [Column.entries]
  · right
    suffices columnTruncate off cut ≠ [] by simpa using this
    cases off with
    | nil => contradiction
    | cons a as =>
      cases cut with
      | nil => contradiction
      | cons b bs => rw [columnTruncate]; split <;> simp

private theorem copy_inactive (c : Column) (off : List Entry) (w : Nat) :
    copyColumn c off [] w = c := by
  cases off <;> simp only [copyColumn,columnTruncate,List.map_nil]
  all_goals
    have z (xs : List Entry) : columnAdd xs [] = xs := by cases xs <;> simp [columnAdd]
    rw [z,recover]

theorem single_snoc_live {p : Expr} {c : Column} (hp : SingleZero p) (hc : c ≠ .nil) :
    SingleZero (p.snoc c) := by
  obtain ⟨tail,e,h⟩ := hp
  refine ⟨tail ++ [c],by simp [Expr.columns,e],?_⟩
  intro a ha
  rcases List.mem_append.mp ha with prv | last
  · exact h _ prv
  · exact (List.mem_singleton.mp last) ▸ hc

theorem single_prefix {p : Expr} {c : Column} (h : SingleZero (p.snoc c))
    (ne : p ≠ .nil) : SingleZero p := by
  obtain ⟨cs,e,nonzero⟩ := h
  cases hcs : p.columns with
  | nil => cases p <;> simp_all [Expr.columns]
  | cons d ds =>
    simp only [Expr.columns,hcs,List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨ds,hcs,fun a ha => nonzero a (by simp [ha])⟩

private theorem single_at_live {p : Expr} (hs : SingleZero p) {i : Nat} (hi : 0 < i)
    {c : Column} (hc : p.columns[i]? = some c) : c ≠ .nil := by
  obtain ⟨tail,e,h⟩ := hs
  cases i with
  | zero => contradiction
  | succ i => exact h c (List.mem_of_getElem? (by simpa [e] using hc : tail[i]? = some c))

private theorem single_fold_live (p : Expr) (hp : SingleZero p) (cs : List Column)
    (hc : ∀ c ∈ cs, c ≠ .nil) : SingleZero (cs.foldl Expr.snoc p) := by
  induction cs generalizing p with
  | nil => exact hp
  | cons c cs ih => exact ih _ (single_snoc_live hp (hc c (.head _))) (fun a h => hc a (.tail _ h))

/-- A zero root cutoff can never make the first entry of any subsequent
column active. Even an empty column's undefined fallback cannot produce a
positive cutoff. -/
private theorem zero_rows {vs : List (List Vertical)} {ps : List (List Addr)} (n : Nat)
    {ts : List (Option Vertical)} (h : thresholdRows vs ps 0 [] n = some ts) :
    ∀ cut ∈ ts, cut = none ∨ cut = some [] := by
  induction n generalizing ts with
  | zero =>
    obtain rfl : [] = ts := Option.some.inj h
    simp
  | succ n ih =>
    rw [thresholdRows] at h
    obtain ⟨pre,preEq,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨entry,rowEq,h⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl : pre ++ [entry] = ts := Option.some.inj h
    intro cut member
    rcases List.mem_append.mp member with left | right
    · exact ih preEq _ left
    obtain rfl := List.mem_singleton.mp right
    by_cases hn : n = 0
    · exact Or.inr (by simpa [thresholdRow,hn] using rowEq.symm)
    · simp only [thresholdRow,Nat.not_lt_zero,↓reduceIte,hn] at rowEq
      generalize hv : (vs[n]?).getD [] = vi at rowEq
      generalize ha : (ps[n]?).getD [] = as at rowEq
      cases vi with
      | nil => exact Or.inl (Option.some.inj rowEq).symm
      | cons t ts =>
        cases as with
        | nil => simp [firstCrossing] at rowEq
        | cons a as =>
          cases lookup : pre[a.1]? with
          | none => simp [firstCrossing,lookup] at rowEq
          | some att =>
            rcases ih preEq att (List.mem_of_getElem? lookup) with rfl | rfl
            · simp [firstCrossing,lookup] at rowEq
            · exact Or.inr (by simpa [firstCrossing,lookup,verticalCmp,lexRun] using rowEq.symm)

private theorem root_row {vs : List (List Vertical)} {ps : List (List Addr)} {b : Vertical}
    (n : Nat) {ts : List (Option Vertical)} (h : thresholdRows vs ps 0 b (n+1) = some ts) :
    ts[0]? = some (some b) := by
  induction n generalizing ts with
  | zero =>
    simp [thresholdRows,thresholdRow] at h
    subst ts
    rfl
  | succ n ih =>
    rw [thresholdRows] at h
    obtain ⟨pre,preEq,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨entry,_,endEq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl : pre ++ [entry] = ts := Option.some.inj endEq
    have get := ih preEq
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1,get]

private theorem zero_cutoffs {p : Expr} {c : Column} {d : SuccessorData}
    (prepared : successorData p c = some d) (r : d.root = 0)
    (cut : d.thresholds[0]? = some (some [])) :
    ∀ t ∈ d.thresholds, t = none ∨ t = some [] := by
  let cols := p.columns ++ [c]
  let vs := cols.map columnVerticals
  let ps := parents cols vs
  let n := p.columns.length
  let i := c.entries.length-1
  change (do
    let (root, _) ← (← ps[n]?)[i]?
    let b := before (← vs[n]?) i
    let off := columnSub c (← cols[root]?)
    let thresholds ← ascensionThreshold vs ps root b
    pure (SuccessorData.mk root off thresholds)) = some d at prepared
  cases hpar : ps[n]? with
  | none => simp [hpar] at prepared
  | some pars =>
   cases hpair : pars[i]? with
   | none => simp [hpar,hpair] at prepared
   | some pair =>
    obtain ⟨root,addr⟩ := pair
    cases hv : vs[n]? with
    | none => simp [hpar,hv] at prepared
    | some v =>
     cases hcol : cols[root]? with
     | none => simp [hpar,hpair,hv,hcol] at prepared
     | some col =>
      cases ht : ascensionThreshold vs ps root (before v i) with
      | none => simp [hpar,hpair,hv,hcol,ht] at prepared
      | some ts =>
       simp [hpar,hpair,hv,hcol,ht] at prepared
       subst d
       change root = 0 at r
       subst root
       change ts[0]? = some (some []) at cut
       have len : vs.length = p.columns.length+1 := by simp [vs,cols]
       change thresholdRows vs _ 0 _ vs.length = some ts at ht
       rw [len] at ht
       have zero := root_row _ ht
       have empty := Option.some.inj (Option.some.inj (zero.symm.trans cut))
       rw [empty] at ht
       exact zero_rows _ ht

private theorem mapped {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (eqn : ∀ i ∈ xs, f i = some (g i)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons,eqn x (.head _),ih (fun i hi => eqn i (.tail _ hi))]

private def rawBlock (p : Expr) (d : SuccessorData) (ts : List Vertical) (w : Nat) : List Column :=
  (List.range (p.columns.length-d.root)).map fun i =>
    let c := p.columns[d.root+i]?.getD .nil
    if d.offset.isEmpty then c else copyColumn c d.offset (ts[d.root+i]?.getD []) w

private theorem rawBlock_eq (p : Expr) (d : SuccessorData) (ts : List Vertical) (w : Nat)
    (ht : d.thresholds = ts.map some) (hl : p.columns.length ≤ ts.length) :
    copiedBlock p d w = some (rawBlock p d ts w) := by
  unfold copiedBlock rawBlock
  apply mapped
  intro i hi
  have bound := List.mem_range.mp hi
  have hc : d.root+i < p.columns.length := by omega
  have hcut : d.root+i < ts.length := by omega
  by_cases off : d.offset.isEmpty <;>
    simp [off,ht,List.getElem?_map,List.getElem?_eq_getElem hc,List.getElem?_eq_getElem hcut]

private theorem rawBlock_trivial {p : Expr} {c : Column} {d : SuccessorData} {ts : List Vertical}
    (prepared : successorData p c = some d) (r : d.root = 0)
    (inactive : d.offset = [] ∨ d.thresholds[0]? = some (some []))
    (ht : d.thresholds = ts.map some) (hl : p.columns.length ≤ ts.length) (w : Nat) :
    rawBlock p d ts w = p.columns := by
  apply List.ext_getElem
  · simp [rawBlock,r]
  · intro i h₁ h₂
    have hcut : i < ts.length := by omega
    simp only [rawBlock,List.getElem_map,List.getElem_range,r,Nat.zero_add,
      List.getElem?_eq_getElem h₂,Option.getD_some]
    rcases inactive with z | z
    · simp [z]
    · have lookup : d.thresholds[i]? = some (some ts[i]) := by
        simp [ht,List.getElem?_map,List.getElem?_eq_getElem hcut]
      rcases zero_cutoffs prepared r z _ (List.mem_of_getElem? lookup) with h | h
      · contradiction
      have eq := Option.some.inj h
      simp [List.getElem?_eq_getElem hcut,eq,copy_inactive]

private theorem rawBlock_live {p : Expr} {d : SuccessorData} {ts : List Vertical}
    (hs : SingleZero p) (active : ¬ (d.root = 0 ∧ (d.offset = [] ∨ d.thresholds[0]? = some (some []))))
    (ht : d.thresholds = ts.map some) (hl : p.columns.length ≤ ts.length) (w : Nat) :
    ∀ c ∈ rawBlock p d ts w, c ≠ .nil := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  have bound := List.mem_range.mp hi
  have ci : d.root+i < p.columns.length := by omega
  have ct : d.root+i < ts.length := by omega
  have lookup := List.getElem?_eq_getElem (l := p.columns) ci
  simp only [lookup,Option.getD_some]
  by_cases before : 0 < d.root+i
  · have live := single_at_live hs before lookup
    split
    · exact live
    · exact copy_live _ (Or.inl live)
  · have r : d.root = 0 := by omega
    have k : i = 0 := by omega
    have off : d.offset ≠ [] := fun z => active ⟨r,Or.inl z⟩
    have cut : ts[d.root+i] ≠ [] := by
      intro eq
      apply active ⟨r,Or.inr ?_⟩
      have eq' : ts[d.root+i]? = some [] := (List.getElem?_eq_getElem ct).trans (congrArg some eq)
      simpa [ht,List.getElem?_map,r,k] using congrArg (Option.map some) eq'
    simp only [List.isEmpty_eq_false_iff.mpr off,Bool.false_eq_true,↓reduceIte,
      List.getElem?_eq_getElem ct,Option.getD_some]
    exact copy_live _ (Or.inr ⟨off,cut⟩)

private def blockChild (p : Expr) (B : Nat → List Column) : Nat → Expr
  | 0 => p
  | n+1 => (B (n+1)).foldl Expr.snoc (blockChild p B n)

private theorem blockChild_eq {p : Expr} {last : Column} {d : SuccessorData} {B : Nat → List Column}
    (prep : successorData p last = some d) (b : ∀ w, copiedBlock p d w = some (B w)) (n : Nat) :
    expandSuccessor p last n = some (blockChild p B n) := by
  rw [expandSuccessor,prep]
  change appendBlocks p d n = _
  induction n with
  | zero => rfl
  | succ n ih => simp [appendBlocks,ih,appendBlock,b,blockChild]

theorem successor_componentCase {p : Expr} {c : Column} {v : Nat}
    (reg : (p.snoc (c.snoc v one)).Regular) (hs : SingleZero (p.snoc (c.snoc v one))) :
    NativeComponentCase (p.snoc (c.snoc v one)) := by
  have ne : p ≠ .nil := fun z => Column.noConfusion (reg.2.1 z)
  have hp := single_prefix hs ne
  obtain ⟨d,ts,prep,root,ht,hl⟩ := successorData_defined p (c.snoc v one)
    (by simp [Column.entries]) reg.positive (reg.1.zero ne)
  let B := rawBlock p d ts
  let child := blockChild p B
  have exp : ∀ n, expandSuccessor p (c.snoc v one) n = some (child n) :=
    blockChild_eq prep (rawBlock_eq _ _ _ · ht (by omega))
  have fsEq : ∀ n, fs (p.snoc (c.snoc v one)) n = some (child n) := exp
  by_cases split : d.root = 0 ∧ (d.offset = [] ∨ d.thresholds[0]? = some (some []))
  · apply NativeComponentCase.copies p hp
    intro n
    rw [fsEq]
    apply congrArg some
    change blockChild p B n = _
    induction n with
    | zero => exact (append_one_zero p).symm
    | succ n ih =>
      have eq := rawBlock_trivial prep split.1 split.2 ht (by omega) (n+1)
      change (B (n+1)).foldl Expr.snoc _ = _
      rw [show B (n+1) = p.columns from eq,Expr.foldl_columns,ih]
      rfl
  · refine .nested child fsEq ?_ ?_
    · intro n
      induction n with
      | zero => exact hp
      | succ n ih => exact single_fold_live _ ih _ (rawBlock_live hp split ht (by omega) _)
    · intro n
      have path := finite_of_nodePath (successor_children_nested_regular (Nat.le_succ n)
        (exp n) (exp (n+1)) (fs_regular _ reg _ (fsEq (n+1))))
      rcases reflTransGen_iff_eq_or_transGen.mp path with he | path
      · have l := congrArg (fun e : Expr => e.columns.length) he
        have width : (B (n+1)).length = p.columns.length-d.root := by simp [B,rawBlock]
        have col (xs : List Column) (q : Expr) :
            (xs.foldl Expr.snoc q).columns = q.columns ++ xs := by
          induction xs generalizing q with
          | nil => simp
          | cons a xs ih => simp [ih,Expr.columns]
        change ((B (n+1)).foldl Expr.snoc (child n)).columns.length = (child n).columns.length at l
        rw [col,List.length_append,width] at l
        omega
      · exact path

end TBMS.Native

