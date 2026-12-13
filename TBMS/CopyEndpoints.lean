import TBMS.GridSupport
import TBMS.NativeParents
import TBMS.Comparison

/-! Native two-pointer addition and truncation introduce no new ordinal
breakpoints. Advancing past a smaller principal leaves the end of the larger
principal unchanged, including when the latter is a limit. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native

def Marked (M : HeightModel) (allowed : Ordinal → Prop) (start : Ordinal) : Vertical → Prop
  | [] => True
  | h :: hs => allowed (start + M.height h) ∧ Marked M allowed (start + M.height h) hs

theorem marked_append (M : HeightModel) (P : Ordinal → Prop) (a : Ordinal) (xs ys : Vertical) :
    Marked M P a (xs ++ ys) ↔ Marked M P a xs ∧ Marked M P (a + wordHeight M xs) ys := by
  induction xs generalizing a with
  | nil => simp [Marked,wordHeight]
  | cons x xs ih => simp [Marked,wordHeight,ih,and_assoc,add_assoc]

theorem marked_iff (M : HeightModel) (P : Ordinal → Prop) (a : Ordinal) (xs : Vertical) :
    Marked M P a xs ↔ ∀ j < xs.length, P (a + wordHeight M (xs.take (j+1))) := by
  induction xs generalizing a with
  | nil => simp [Marked]
  | cons x xs ih =>
    simp only [Marked,ih]
    constructor
    · rintro ⟨start,tail⟩ j hj
      cases j with
      | zero => simpa [wordHeight] using start
      | succ k => simpa [wordHeight,add_assoc] using tail k (by simpa using hj)
    · intro all
      exact ⟨by simpa [wordHeight] using all 0 (by simp), fun j hj => by
        simpa [wordHeight,add_assoc] using all (j+1) (by simpa using hj)⟩

def mergeHeads (keep : Bool) : Vertical → Vertical → Vertical
  | [], bs => if keep then bs else []
  | a::as, [] => if keep then a::as else []
  | a::as, b::bs =>
    match cmp a b with
    | .lt => a :: mergeHeads keep as (b::bs)
    | .eq => b :: mergeHeads keep as bs
    | .gt => b :: mergeHeads keep (a::as) bs
termination_by a b => a.length + b.length

theorem add_heads (xs ys : List Entry) :
    (columnAdd xs ys).map Prod.snd = mergeHeads true (xs.map Prod.snd) (ys.map Prod.snd) := by
  cases xs with
  | nil => simp [columnAdd,mergeHeads]
  | cons x xs =>
    cases ys with
    | nil => simp [columnAdd,mergeHeads]
    | cons y ys =>
      simp only [List.map_cons]
      rw [columnAdd,mergeHeads]
      cases cmp x.2 y.2
      · exact congrArg (List.cons _) (add_heads xs (y::ys))
      · exact congrArg (List.cons _) (add_heads xs ys)
      · exact congrArg (List.cons _) (add_heads (x::xs) ys)
termination_by xs.length + ys.length

theorem truncate_heads (xs : List Entry) (ys : Vertical) :
    (columnTruncate xs ys).map Prod.snd = mergeHeads false (xs.map Prod.snd) ys := by
  cases xs with
  | nil => simp [columnTruncate,mergeHeads]
  | cons x xs =>
    cases ys with
    | nil => simp [columnTruncate,mergeHeads]
    | cons y ys =>
      simp only [List.map_cons]
      rw [columnTruncate,mergeHeads]
      cases cmp x.2 y
      · exact congrArg (List.cons _) (truncate_heads xs (y::ys))
      · exact congrArg (List.cons _) (truncate_heads xs ys)
      · exact congrArg (List.cons _) (truncate_heads (x::xs) ys)
termination_by xs.length + ys.length

private theorem marked_merge (M : HeightModel) (P : Ordinal → Prop) (start : Ordinal)
    (keep : Bool) (xs ys : Vertical) (ax : ∀ k ∈ xs, M.admits k) (ay : ∀ k ∈ ys, M.admits k)
    (mx : Marked M P start xs) (my : Marked M P start ys) :
    Marked M P start (mergeHeads keep xs ys) := by
  cases xs with
  | nil => cases keep <;> simp_all [mergeHeads,Marked]
  | cons a xs =>
    cases ys with
    | nil => cases keep <;> simp_all [mergeHeads,Marked]
    | cons b ys =>
      have aa := ax a (.head _)
      have ab := ay b (.head _)
      have spec := M.comparison a b aa ab
      rw [mergeHeads]
      cases e : cmp a b with
      | lt =>
        have h : M.height a < M.height b := by simpa [e] using spec
        have shift : start + M.height a + M.height b = start + M.height b := by
          rw [add_assoc,(M.principal b ab).add_eq_right h]
        exact ⟨mx.1,marked_merge M P _ keep xs (b::ys) (fun k hk => ax k (.tail a hk))
          ay mx.2 (by simpa only [Marked,shift] using my)⟩
      | eq =>
        have h : M.height a = M.height b := by simpa [e] using spec
        exact ⟨my.1,marked_merge M P _ keep xs ys (fun k hk => ax k (.tail a hk))
          (fun k hk => ay k (.tail b hk)) (h ▸ mx.2) my.2⟩
      | gt =>
        have h : M.height b < M.height a := by simpa [e] using spec
        have shift : start + M.height b + M.height a = start + M.height a := by
          rw [add_assoc,(M.principal a aa).add_eq_right h]
        exact ⟨my.1,marked_merge M P _ keep (a::xs) ys ax (fun k hk => ay k (.tail b hk))
          (by simpa only [Marked,shift] using mx) my.2⟩
termination_by xs.length + ys.length

theorem marked_columnAdd (M : HeightModel) (P : Ordinal → Prop) (start : Ordinal)
    (xs ys : List Entry) (ax : Admitted M xs) (ay : Admitted M ys)
    (mx : Marked M P start (xs.map Prod.snd)) (my : Marked M P start (ys.map Prod.snd)) :
    Marked M P start ((columnAdd xs ys).map Prod.snd) := by
  rw [add_heads]
  apply marked_merge M P start _ _ _ _ _ mx my <;>
    rintro k hk <;> obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
  · exact ax a ha
  · exact ay a ha

theorem marked_columnTruncate (M : HeightModel) (P : Ordinal → Prop) (start : Ordinal)
    (xs : List Entry) (ys : Vertical) (ax : Admitted M xs) (ay : ∀ h ∈ ys, M.admits h)
    (mx : Marked M P start (xs.map Prod.snd)) (my : Marked M P start ys) :
    Marked M P start ((columnTruncate xs ys).map Prod.snd) := by
  rw [truncate_heads]
  apply marked_merge M P start _ _ _ _ ay mx my
  rintro k hk
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
  exact ax a ha

theorem merge_mem (keep : Bool) (xs ys : Vertical) {h : Expr}
    (mem : h ∈ mergeHeads keep xs ys) : h ∈ xs ∨ h ∈ ys := by
  cases xs with
  | nil => cases keep <;> simp_all [mergeHeads]
  | cons a xs =>
    cases ys with
    | nil => cases keep <;> simp_all [mergeHeads]
    | cons b ys =>
      rw [mergeHeads] at mem
      cases e : cmp a b <;> rw [e] at mem
      · rcases List.mem_cons.mp mem with rfl | rest
        · simp
        · rcases merge_mem keep xs (b::ys) rest with h | h
          · exact .inl (.tail _ h)
          · exact .inr h
      · rcases List.mem_cons.mp mem with rfl | rest
        · simp
        · rcases merge_mem keep xs ys rest with h | h
          · exact .inl (.tail _ h)
          · exact .inr (.tail _ h)
      · rcases List.mem_cons.mp mem with rfl | rest
        · simp
        · rcases merge_mem keep (a::xs) ys rest with h | h
          · exact .inl h
          · exact .inr (.tail _ h)
termination_by xs.length + ys.length

theorem admitted_iff_heads (M : HeightModel) (xs : List Entry) : Admitted M xs ↔
    ∀ h ∈ xs.map Prod.snd, M.admits h := by
  constructor
  · rintro ha h hh
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hh
    exact ha e he
  · exact fun ha e he => ha _ (List.mem_map_of_mem he)

theorem entries_of_list (xs : List Entry) : (Column.ofEntries xs).entries = xs := by
  suffices ∀ c : Column, (xs.foldl (fun a e => a.snoc e.1 e.2) c).entries = c.entries ++ xs from
    this .nil
  induction xs with
  | nil => simp
  | cons e xs ih => simp [ih,Column.entries]

theorem copy_marked (M : HeightModel) (P : Ordinal → Prop) (c : Column) (off : List Entry)
    (cut : Vertical) (w : Nat) (ac : Admitted M c.entries) (ao : Admitted M off)
    (av : ∀ h ∈ cut, M.admits h) (mc : Marked M P 0 (c.entries.map Prod.snd))
    (mo : Marked M P 0 (off.map Prod.snd)) (mv : Marked M P 0 cut) :
    Admitted M (copyColumn c off cut w).entries ∧
      Marked M P 0 ((copyColumn c off cut w).entries.map Prod.snd) := by
  let scaled := (columnTruncate off cut).map (fun e => (e.1*w,e.2))
  have hs : scaled.map Prod.snd = (columnTruncate off cut).map Prod.snd := by
    simp [scaled,List.map_map,Function.comp_def]
  have as : Admitted M scaled := by
    rw [admitted_iff_heads,hs,truncate_heads]
    intro h hh
    rcases merge_mem false _ _ hh with mem | mem
    · exact (admitted_iff_heads ..).mp ao h mem
    · exact av h mem
  change Admitted M (Column.ofEntries (columnAdd c.entries scaled)).entries ∧ _
  simp only [copyColumn,entries_of_list]
  constructor
  · rw [admitted_iff_heads,add_heads]
    intro h hh
    rcases merge_mem true _ _ hh with mem | mem
    · exact (admitted_iff_heads ..).mp ac h mem
    · exact (admitted_iff_heads ..).mp as h mem
  · apply marked_columnAdd M P 0 _ scaled ac as mc
    rw [hs]
    exact marked_columnTruncate M P 0 off cut ao av mo mv

theorem marked_verticalAdd_single (M : HeightModel) (P : Ordinal → Prop) (v : Vertical) (h : Expr)
    (old : Marked M P 0 v) (top : P (wordHeight M (verticalAdd v [h]))) :
    Marked M P 0 (verticalAdd v [h]) := by
  induction v using List.reverseRecOn with
  | nil => simpa [verticalAdd,Marked,wordHeight] using top
  | append_singleton xs x ih =>
    by_cases less : cmp x h = .lt
    · have eqn : verticalAdd (xs ++ [x]) [h] = verticalAdd xs [h] := by simp [verticalAdd,less]
      rw [eqn] at top ⊢
      exact ih ((marked_append ..).mp old).1 top
    · have eqn : verticalAdd (xs ++ [x]) [h] = (xs ++ [x]) ++ [h] := by simp [verticalAdd,less]
      rw [eqn] at top ⊢
      exact (marked_append ..).mpr ⟨old,by simpa [Marked,wordHeight_append,wordHeight,add_assoc] using top⟩

theorem stored_words_marked (M : HeightModel) (P : Ordinal → Prop) (c : Column)
    (ok : ∀ v ∈ columnVerticals c, P (wordHeight M v)) :
    ∀ v ∈ columnVerticals c, Marked M P 0 v := by
  cases c with
  | nil => simp [columnVerticals,Column.entries]
  | snoc p val h =>
    let vs := columnVerticals p
    let last := vs.getLast?.getD []
    have eqn : columnVerticals (p.snoc val h) = vs ++ [verticalAdd last [h]] := by
      simp [columnVerticals,Column.entries,List.foldl_append,last,vs]
    rw [eqn] at ok ⊢
    have prev := stored_words_marked M P p (fun _ hv => ok _ (List.mem_append_left _ hv))
    have known : Marked M P 0 last := by
      cases hl : vs.getLast? with
      | none => simp [last,hl,Marked]
      | some k =>
        obtain ⟨l,he⟩ := List.getLast?_eq_some_iff.mp hl
        exact (show last = k by simp [last,hl]) ▸ prev k (by change k ∈ vs; simp [he])
    intro v hv
    rcases List.mem_append.mp hv with old | new
    · exact prev _ old
    · obtain rfl := List.mem_singleton.mp new
      exact marked_verticalAdd_single M P last h known (ok _ (by simp))

def Allowed (M : HeightModel) (x : Expr) (t : Ordinal) : Prop := t = 0 ∨ t ∈ endpoints M x

theorem column_marked_iff (M : HeightModel) (P : Ordinal → Prop) (c : Column)
    (ad : Admitted M c.entries) :
    Marked M P 0 (c.entries.map Prod.snd) ↔ ∀ v ∈ columnVerticals c, P (wordHeight M v) := by
  rw [marked_iff]
  constructor
  · intro h v hv
    obtain ⟨j,hj,eqn⟩ := List.mem_iff_getElem.mp hv
    have lt : j < c.entries.length := columnVerticals_length c ▸ hj
    obtain ⟨t,ht,hval⟩ := columnVerticals_end M c ad j lt
    rw [List.getElem?_eq_getElem hj,eqn] at ht
    cases Option.some.inj ht
    rw [hval]
    simpa [entryStart,List.map_take] using h j (by simpa using lt)
  · intro h j hj
    obtain ⟨v,hv,eqn⟩ := columnVerticals_end M c ad j (by simpa using hj)
    simpa [eqn,entryStart,List.map_take] using h v (List.mem_of_getElem? hv)

theorem original_marked {M : HeightModel} {x : Expr} {c : Column} (hc : c ∈ x.columns)
    (ad : Admitted M c.entries) : Marked M (Allowed M x) 0 (c.entries.map Prod.snd) :=
  (column_marked_iff M (Allowed M x) c ad).mpr (fun v hv => by
    by_cases h : wordHeight M v = 0
    · exact .inl h
    · exact .inr (mem_endpoints.mpr ⟨h,c,hc,v,hv,rfl⟩))

theorem grid_word_marked {M : HeightModel} (adm : Admissible M) {x : Expr} {v : Vertical}
    (ad : ∀ c ∈ x.columns, Admitted M c.entries) (hv : (nativeGrid M adm x).present v) :
    Marked M (Allowed M x) 0 v := by
  have unique (w : Vertical) (hw : Canonical M w) (eqn : wordHeight M v = wordHeight M w) : v = w := by
    have ord := verticalCmp_spec M adm.positive v w hv.1.1 hw.1 hv.1.2 hw.2
    apply (verticalCmp_eq_iff ..).mp
    cases e : verticalCmp v w <;> simp_all
  rcases hv.2 with zero | mem
  · have e := unique [] (by simp [Canonical]) (by simpa [wordHeight] using zero)
    simp [e,Marked]
  · obtain ⟨_,c,hc,w,hw,eqn⟩ := mem_endpoints.mp mem
    rw [unique w (columnVerticals_canonical M c (ad c hc) w hw) eqn.symm]
    exact stored_words_marked M _ c ((column_marked_iff M _ c (ad c hc)).mp (original_marked hc (ad c hc))) w hw

end TBMS.Geometry
