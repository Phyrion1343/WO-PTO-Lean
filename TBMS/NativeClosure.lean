import TBMS.NativeRegular
import TBMS.BandsSubtraction

namespace TBMS.Native

private def EntryOK (e : Entry) := 0 < e.1 ∧ e.2.Regular
private def EntriesOK (es : List Entry) := ∀ e ∈ es, EntryOK e
private def WordOK (v : Vertical) := ∀ h ∈ v, h.Regular

private theorem EntriesOK.cons {e : Entry} {es : List Entry} (h : EntryOK e) (hs : EntriesOK es) :
    EntriesOK (e::es) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs _ hx

private theorem add_ok (xs ys : List Entry) (hx : EntriesOK xs) (hy : EntriesOK ys) :
    EntriesOK (columnAdd xs ys) := by
  cases xs with
  | nil => simpa [columnAdd] using hy
  | cons a as =>
    cases ys with
    | nil => simpa [columnAdd] using hx
    | cons b bs =>
      have av := hx a (.head _)
      have bv := hy b (.head _)
      have atail : EntriesOK as := fun e he => hx e (.tail _ he)
      have btail : EntriesOK bs := fun e he => hy e (.tail _ he)
      have sum : 0 < a.1 + b.1 := Nat.add_pos_left av.1 _
      rw [columnAdd]
      cases cmp a.2 b.2 with
      | lt => exact (add_ok as (b::bs) atail hy).cons ⟨sum, av.2⟩
      | eq => exact (add_ok as bs atail btail).cons ⟨sum, bv.2⟩
      | gt => exact (add_ok (a::as) bs hx btail).cons ⟨sum, bv.2⟩
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp_all <;> omega

private theorem truncate_ok (xs : List Entry) (ys : Vertical) (hx : EntriesOK xs) (hy : WordOK ys) :
    EntriesOK (columnTruncate xs ys) := by
  cases xs with
  | nil => simp [columnTruncate, EntriesOK]
  | cons a as =>
    cases ys with
    | nil => simp [columnTruncate, EntriesOK]
    | cons b bs =>
      have av := hx a (.head _)
      have bv := hy b (.head _)
      have atail : EntriesOK as := fun e he => hx e (.tail _ he)
      have btail : WordOK bs := fun e he => hy e (.tail _ he)
      rw [columnTruncate]
      cases cmp a.2 b with
      | lt => exact (truncate_ok as (b::bs) atail hy).cons av
      | eq => exact (truncate_ok as bs atail btail).cons ⟨av.1,bv⟩
      | gt => exact (truncate_ok (a::as) bs hx btail).cons ⟨av.1,bv⟩
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp_all <;> omega

private theorem ofEntries_regular (es : List Entry) (h : EntriesOK es) : (Column.ofEntries es).Regular := by
  suffices ∀ c : Column, c.Regular → (es.foldl (fun acc e => acc.snoc e.1 e.2) c).Regular by
    exact this _ trivial
  induction es with
  | nil => exact fun _ hc => hc
  | cons e es ih =>
    exact fun c hc => ih (fun x hx => h _ (.tail e hx)) (c.snoc e.1 e.2) ⟨hc,h _ (.head _)⟩

private theorem copy_ok (c : Column) (off : List Entry) (a : Vertical) (w : Nat)
    (hc : c.Regular) (hoff : EntriesOK off) (ha : WordOK a) (hw : 0 < w) :
    (copyColumn c off a w).Regular := by
  apply ofEntries_regular
  apply add_ok _ _ (fun _ he => hc.entry he)
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have h := truncate_ok off a hoff ha x hx
  exact ⟨Nat.mul_pos h.1 hw, h.2⟩

private theorem addWord_ok (a b : Vertical) (ha : WordOK a) (hb : WordOK b) :
    WordOK (verticalAdd a b) := by
  cases b with
  | nil => exact ha
  | cons h t =>
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ha _ (List.mem_reverse.mp (List.dropWhile_subset _ (List.mem_reverse.mp h)))
    · exact hb _ h

private theorem columnVerticals_ok (c : Column) (hc : c.Regular) :
    ∀ v ∈ columnVerticals c, WordOK v := by
  let add := fun (vs : List Vertical) (e : Entry) =>
    vs ++ [verticalAdd (vs.getLast?.getD []) [e.2]]
  suffices ∀ (es : List Entry) (vs : List Vertical), EntriesOK es → (∀ v ∈ vs, WordOK v) →
      ∀ v ∈ es.foldl add vs, WordOK v by
    exact this _ [] (fun _ he => hc.entry he) (by simp)
  intro es
  induction es with
  | nil => exact fun _ _ h => h
  | cons e es ih =>
    intro vs he hv
    apply ih _ (fun x hx => he _ (.tail e hx))
    intro v hm
    rcases List.mem_append.mp hm with h | h
    · exact hv _ h
    · obtain rfl := List.mem_singleton.mp h
      apply addWord_ok
      · cases hl : vs.getLast? with
        | none => simp [WordOK]
        | some a => exact hv a (List.mem_of_getLast? hl)
      · simpa [WordOK] using (he e (.head _)).2

private theorem before_ok {vs : List Vertical} (hs : ∀ v ∈ vs, WordOK v) (j : Nat) :
    WordOK (before vs j) := by
  cases j with
  | zero => simp [before, WordOK]
  | succ j =>
    cases h : vs[j]? with
    | none => simp [before, h, WordOK]
    | some v => simpa [before, h] using hs v (List.mem_of_getElem? h)

private def ThresholdsOK (ts : List (Option Vertical)) := ∀ t, some t ∈ ts → WordOK t

private theorem crossing_ok (r : Nat) (ts : List (Option Vertical)) (ht : ThresholdsOK ts)
    (pos : Vertical) (hp : WordOK pos) (vs : List Vertical) (hv : ∀ v ∈ vs, WordOK v)
    (as : List Addr) {v : Vertical} (out : firstCrossing r ts pos vs as = some (some v)) : WordOK v := by
  induction vs generalizing pos as with
  | nil => simp [firstCrossing] at out
  | cons a xs ih =>
    cases as with
    | nil => simp [firstCrossing] at out
    | cons pair rest =>
      rcases pair with ⟨p,j⟩
      rw [firstCrossing] at out
      by_cases hr : p < r
      · have e : pos = v := by simpa [hr] using out
        exact e ▸ hp
      · cases hg : ts[p]? with
        | none => simp [hr, hg] at out
        | some o =>
          cases o with
          | none => simp [hr, hg] at out
          | some cut =>
            by_cases hs : verticalCmp pos cut = .lt
            · by_cases hh : verticalCmp a cut = .lt
              · apply ih a (hv _ (.head _)) (fun w hw => hv _ (.tail _ hw)) rest
                simpa [hr, hg, hs, hh] using out
              · have e : cut = v := by simpa [hr, hg, hs, hh] using out
                exact e ▸ ht _ (List.mem_of_getElem? hg)
            · have e : pos = v := by simpa [hr, hg, hs] using out
              exact e ▸ hp

private theorem thresholdRow_ok (r i : Nat) (b : Vertical) (hb : WordOK b)
    (ts : List (Option Vertical)) (ht : ThresholdsOK ts)
    (vi : List Vertical) (hv : ∀ v ∈ vi, WordOK v) (as : List Addr)
    {v : Vertical} (out : thresholdRow r i b ts vi as = some (some v)) : WordOK v := by
  by_cases hr : i < r
  · have e : ([] : Vertical) = v := by simpa [thresholdRow, hr] using out
    simp [← e, WordOK]
  · by_cases he : i = r
    · have e : b = v := by simpa [thresholdRow, he] using out
      exact e ▸ hb
    · cases hh : firstCrossing r ts [] vi as with
      | none => simp [thresholdRow, hr, he, hh] at out
      | some value =>
        cases value with
        | none =>
          have e : vi.getLast? = some v := by simpa [thresholdRow, hr, he, hh] using out
          exact hv _ (List.mem_of_getLast? e)
        | some u =>
          have e : u = v := by simpa [thresholdRow, hr, he, hh] using out
          exact e ▸ crossing_ok r ts ht [] (by simp [WordOK]) vi hv as hh

private theorem thresholds_ok (vs : List (List Vertical)) (ps : List (List Addr)) (r : Nat)
    (b : Vertical) (hb : WordOK b) (hv : ∀ vi ∈ vs, ∀ v ∈ vi, WordOK v)
    (i : Nat) {ts : List (Option Vertical)} (out : thresholdRows vs ps r b i = some ts) :
    ThresholdsOK ts := by
  induction i generalizing ts with
  | zero =>
    obtain rfl : [] = ts := Option.some.inj out
    simp [ThresholdsOK]
  | succ i ih =>
    rw [thresholdRows] at out
    cases h : thresholdRows vs ps r b i with
    | none => simp [h] at out
    | some old =>
      let vi := vs[i]?.getD []
      let as := ps[i]?.getD []
      cases hc : thresholdRow r i b old vi as with
      | none =>
        have hc' : thresholdRow r i b old (vs[i]?.getD []) (ps[i]?.getD []) = none := hc
        simp [h, hc'] at out
      | some o =>
        have hc' : thresholdRow r i b old (vs[i]?.getD []) (ps[i]?.getD []) = some o := hc
        have e : old ++ [o] = ts := by simpa [h, hc'] using out
        subst ts
        intro v hm
        rcases List.mem_append.mp hm with hm | hm
        · exact ih h v hm
        · obtain rfl : some v = o := List.mem_singleton.mp hm
          apply thresholdRow_ok r i b hb old (ih h) vi _ as hc
          cases hg : vs[i]? with
          | none => simp [vi, hg]
          | some row => simpa [vi, hg] using hv row (List.mem_of_getElem? hg)

private theorem prepared_ok {p : Expr} {c : Column} (hp : p.Regular) (hc : c.Regular)
    {d : SuccessorData} (out : successorData p c = some d) :
    EntriesOK d.offset ∧ ThresholdsOK d.thresholds := by
  let cols := p.columns ++ [c]
  let vs := cols.map columnVerticals
  let ps := parents cols vs
  let n := p.columns.length
  let j := c.entries.length-1
  have vgood : ∀ row ∈ vs, ∀ v ∈ row, WordOK v := by
    intro row hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    apply columnVerticals_ok
    rcases List.mem_append.mp hq with hm | hm
    · exact hp.column hm
    · simpa using List.mem_singleton.mp hm ▸ hc
  change (do
    let (r, _) ← (← ps[n]?)[j]?
    let base := before (← vs[n]?) j
    let off := columnSub c (← cols[r]?)
    let ts ← ascensionThreshold vs ps r base
    pure (SuccessorData.mk r off ts)) = some d at out
  obtain ⟨as, _, out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨⟨r,k⟩, _, out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨vi, hvi, out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨q, _, out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨ts, hts, out⟩ := Option.bind_eq_some_iff.mp out
  obtain rfl : SuccessorData.mk r (columnSub c q) ts = d := Option.some.inj out
  constructor
  · intro e he
    obtain ⟨hv, k, hk⟩ := TBMS.Bands.columnSub_entry c q he
    exact ⟨hv, (hc.entry hk).2⟩
  · exact thresholds_ok vs ps r (before vi j)
      (before_ok (vgood vi (List.mem_of_getElem? hvi)) j) vgood _ hts

private theorem mapM_mem_result {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; simp at hy
  | cons x xs ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : b::bs = ys := Option.some.inj h
    rcases List.mem_cons.mp hy with rfl | hr
    · exact ⟨x, .head _, hb⟩
    · obtain ⟨a, ha, hab⟩ := ih hbs hr
      exact ⟨a, .tail _ ha, hab⟩

private theorem copied_ok {p : Expr} (hp : p.Regular) (d : SuccessorData)
    (hoff : EntriesOK d.offset) (ht : ThresholdsOK d.thresholds)
    (w : Nat) (hw : 0 < w) {cs : List Column} (out : copiedBlock p d w = some cs) :
    ∀ c ∈ cs, c.Regular := by
  intro c hc
  obtain ⟨i, _, hi⟩ := mapM_mem_result out hc
  obtain ⟨q, hq, hi⟩ := Option.bind_eq_some_iff.mp hi
  have hqr := hp.column (List.mem_of_getElem? hq)
  by_cases h : d.offset.isEmpty
  · have e : q = c := by simpa [h] using hi
    exact e ▸ hqr
  · simp only [if_neg h] at hi
    obtain ⟨oo, hg, hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨cut, hcut, hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain rfl : oo = some cut := hcut
    obtain rfl := Option.some.inj hi
    exact copy_ok q d.offset cut w hqr hoff (ht _ (List.mem_of_getElem? hg)) hw

private theorem fold_columns_regular (p : Expr) (hp : p.Regular) (ne : p ≠ .nil)
    (cs : List Column) (h : ∀ c ∈ cs, c.Regular) :
    (cs.foldl Expr.snoc p).Regular ∧ cs.foldl Expr.snoc p ≠ .nil := by
  induction cs generalizing p with
  | nil => exact ⟨hp, ne⟩
  | cons c cs ih =>
    exact ih (p.snoc c) ⟨hp, fun e => False.elim (ne e), h c (.head _)⟩
      (by simp) (fun q hq => h q (.tail _ hq))

theorem expandSuccessor_regular {p : Expr} {c : Column} (hp : p.Regular) (ne : p ≠ .nil)
    (hc : c.Regular) (i : Nat) {b : Expr} (out : expandSuccessor p c i = some b) : b.Regular := by
  obtain ⟨d, hd, hblocks⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨hoff, ht⟩ := prepared_ok hp hc hd
  suffices ∀ i b, appendBlocks p d i = some b → b.Regular ∧ b ≠ .nil from (this _ _ hblocks).1
  intro k
  induction k with
  | zero =>
    intro x hx
    obtain rfl : p = x := Option.some.inj hx
    exact ⟨hp, ne⟩
  | succ k ih =>
    intro x hx
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨cs, hcs, e⟩ := Option.map_eq_some_iff.mp hx
    obtain rfl := e
    exact fold_columns_regular y (ih y hy).1 (ih y hy).2 cs
      (copied_ok hp d hoff ht (k+1) (by omega) hcs)

theorem fs_regular (a : Expr) (ha : a.Regular) (i : Nat) {b : Expr} (out : fs a i = some b) :
    b.Regular := by
  cases a with
  | nil =>
    obtain rfl : Expr.nil = b := Option.some.inj out
    trivial
  | snoc p c =>
    cases c with
    | nil =>
      obtain rfl : p = b := Option.some.inj out
      exact ha.1
    | snoc c v h =>
      rw [fs] at out
      split at out
      · exact expandSuccessor_regular ha.1 (fun he => Column.noConfusion (ha.2.1 he)) ha.2.2 i out
      · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp out
        exact replaceHeight_regular ha (fs_regular h ha.2.2.2.2 i hd)

theorem tower_regular (n : Nat) : (tower n).Regular := by
  induction n with
  | zero => exact ⟨trivial, fun _ => rfl, trivial⟩
  | succ n ih => exact ⟨⟨trivial, fun _ => rfl, trivial⟩, by simp [one], trivial, by decide, ih⟩

def Node.Regular : Node → Prop
  | .limit => True
  | .finite x => x.Regular

theorem step_regular {x y : Node} (s : Step x y) (hy : y.Regular) : x.Regular := by
  cases s with
  | limit n => exact tower_regular n
  | finite a _ i _ h => exact fs_regular a hy i h

theorem generated_regular {x : Node} (path : Relation.ReflTransGen Step x .limit) : x.Regular := by
  suffices ∀ y, Relation.ReflTransGen Step x y → y.Regular → x.Regular from this .limit path trivial
  intro y p hy
  induction p with
  | refl => exact hy
  | tail _ h ih => exact ih (step_regular h hy)

theorem generated_fs_defined (a : Expr) (h : Relation.ReflTransGen Step (.finite a) .limit) (i : Nat) :
    ∃ b, fs a i = some b :=
  fs_defined a (generated_regular h) i

end TBMS.Native
