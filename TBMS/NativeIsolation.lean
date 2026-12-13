import TBMS.NativeRegular

/-! The original parent and threshold algorithms commute with a shift past a
literal zero column. The unrestricted physical prefix is allowed to have
missing parent records of its own. -/
namespace TBMS.Native

private def shifted (k : Nat) (a : Addr) : Addr := (k + a.1, a.2)

private theorem shifted_get {pre xs : List α} (k : Nat) (h : pre.length = k) (j : Nat) :
    (pre ++ xs)[k+j]? = xs[j]? := by
  simp [List.getElem?_append, h] <;> omega

private theorem parent_get {pre : List (List Addr)} {xs : List (List Addr)}
    {k : Nat} (h : pre.length = k) (j : Nat) :
    (pre ++ xs.map (List.map (shifted k)))[k+j]? = xs[j]?.map (List.map (shifted k)) := by
  rw [shifted_get k h, List.getElem?_map]

private theorem verticalParent_shift (j : Nat) (pos : Vertical) (as : List Addr) (vs : List Vertical) :
    verticalParent pos (as.map (shifted j)) vs = (verticalParent pos as vs).map (shifted j) := by
  simp [verticalParent, List.getElem?_map]

private theorem previous_shift {k p : Nat} (hp : 0 < p) :
    previous (k+p) = (previous p).map (k+·) := by
  cases p with
  | zero => omega
  | succ p => rfl

private theorem seek_none (cols : List Column) (vs : List (List Vertical)) (ps : List (List Addr))
    (j val : Nat) (pos : Vertical) (fuel : Nat) :
    seekParent cols vs ps j val pos fuel none = none := by cases fuel <;> rfl

private theorem seek_shift {cols : List Column} {vs : List (List Vertical)} {ps : List (List Addr)}
    {pre : List Column} {vpre : List (List Vertical)} {ppre : List (List Addr)} {k : Nat}
    (hc : pre.length = k) (hv : vpre.length = k) (hp : ppre.length = k)
    (zero : cols[0]? = some .nil) (j val : Nat) (pos : Vertical) (fuel p : Nat)
    {a : Addr} (out : seekParent cols vs ps j val pos fuel (some p) = some a) :
    seekParent (pre ++ cols) (vpre ++ vs) (ppre ++ ps.map (List.map (shifted k)))
      j val pos (k+fuel) (some (k+p)) = some (shifted k a) := by
  induction fuel generalizing p with
  | zero => simp [seekParent] at out
  | succ fuel ih =>
    rw [Nat.add_succ, seekParent, shifted_get k hc p]
    rw [seekParent] at out
    cases he : cols[p]? with
    | none => simp [he] at out
    | some col =>
      by_cases empty : col.entries = []
      · by_cases vpos : 0 < val
        · have ea : (p,0) = a := by simpa [he, empty, vpos] using out
          subst a
          simp [empty, vpos, shifted]
        · simp [he, empty, vpos] at out
      · have posp : 0 < p := by
          cases p with
          | zero =>
            have e : col = .nil := Option.some.inj (he.symm.trans zero)
            simp [e, Column.entries] at empty
          | succ p => omega
        cases hrow : vs[p]? with
        | none => simp [he, empty, hrow] at out
        | some vi =>
          let t := if j = 0 then 0 else indexAfter vi pos
          have fld : (if j = 0 then 0 else indexAfter vi pos) = t := rfl
          simp only [he, shifted_get k hv p, hrow] at out ⊢
          cases ht : col.entries[t]? with
          | none =>
            have ea : (p,t) = a := by simpa [empty, fld, ht] using out
            subst a
            simp [empty, fld, ht, shifted]
          | some e =>
            by_cases ltval : e.1 < val
            · have ea : (p,t) = a := by simpa [empty, fld, ht, ltval] using out
              subst a
              simp [empty, fld, ht, ltval, shifted]
            · by_cases jz : j = 0
              · obtain ⟨q, hq⟩ : ∃ q, previous p = some q := by
                  cases p with
                  | zero => omega
                  | succ p => exact ⟨p, rfl⟩
                have tzero : t = 0 := by simp [t, jz]
                have ht' : col.entries[0]? = some e := by simpa [tzero] using ht
                have cont := ih q (by simpa [empty, jz, ht', ltval, hq] using out)
                simpa [empty, jz, ht', ltval, previous_shift posp, hq] using cont
              · have ts : indexAfter vi pos = t := by simp [t, jz]
                cases hps : ps[p]? with
                | none => simp [empty, jz, ts, ht, ltval, hps, seek_none] at out
                | some as =>
                  cases hpa : verticalParent pos as vi with
                  | none => simp [empty, jz, ts, ht, ltval, hps, hpa, seek_none] at out
                  | some parent =>
                    have cont := ih parent.1 (by simpa [empty, jz, ts, ht, ltval, hps, hpa] using out)
                    simpa [empty, jz, ts, ht, ltval, parent_get hp, hps, verticalParent_shift, hpa, shifted] using cont

private theorem row_shift {cols : List Column} {vs : List (List Vertical)} {ps : List (List Addr)}
    {pre : List Column} {vpre : List (List Vertical)} {ppre : List (List Addr)} {k : Nat}
    (hc : pre.length = k) (hv : vpre.length = k) (hp : ppre.length = k)
    (zero : cols[0]? = some .nil) (i : Nat) (vi : List Vertical) (j p : Nat) (es : List Entry)
    (complete : (parentRow cols vs ps i vi j (some p) es).length = es.length) :
    parentRow (pre ++ cols) (vpre ++ vs) (ppre ++ ps.map (List.map (shifted k)))
      (k+i) vi j (some (k+p)) es = (parentRow cols vs ps i vi j (some p) es).map (shifted k) := by
  induction es generalizing j p with
  | nil => rfl
  | cons e es ih =>
    cases h : seekParent cols vs ps j e.1 (before vi j) i (some p) with
    | none => simp [parentRow, h] at complete
    | some a =>
      have h' := seek_shift hc hv hp zero j e.1 (before vi j) i p h
      simp only [parentRow, h', h, List.map_cons, List.cons.injEq, true_and, shifted]
      exact ih _ _ (by simpa [parentRow, h] using complete)

private theorem parentRows_shift (pre cols : List Column)
    (pos : PositiveColumns cols) (zero : cols[0]? = some .nil) (n : Nat) (hn : n ≤ cols.length) :
    let k := pre.length
    let old := cols.map columnVerticals
    let all := pre.map columnVerticals ++ old
    parentRows (pre ++ cols) all (k+n) = parentRows (pre ++ cols) all k ++
      (parentRows cols old n).map (List.map (shifted k)) := by
  let k := pre.length
  let old := cols.map columnVerticals
  let pv := pre.map columnVerticals
  let all := pv ++ old
  let headRows := parentRows (pre ++ cols) all k
  change parentRows (pre ++ cols) all (k+n) = headRows ++ (parentRows cols old n).map _
  have hvlen : pv.length = k := List.length_map ..
  have hplen : headRows.length = k := parentRows_length .. 
  induction n with
  | zero => simp [headRows, parentRows]
  | succ n ih =>
    have foot := ih (by omega)
    let ps := parentRows cols old n
    let c := cols[n]?.getD .nil
    let vi := old[n]?.getD []
    let as := parentRow cols old ps n vi 0 (previous n) c.entries
    have adjust : parentRow (pre ++ cols) all (headRows ++ ps.map (List.map (shifted k)))
        (k+n) vi 0 (previous (k+n)) c.entries = as.map (shifted k) := by
      cases n with
      | zero => simp [c, as, zero, Column.entries, parentRow]
      | succ t =>
        obtain ⟨cn, _, row, hcn, _, hrow, _, hl, _⟩ :=
          parentRows_window cols pos zero (t+2) hn (t+1) (by omega) (by omega)
        have hrow' : as = row := by
          change (parentRows cols old (t+1+1))[t+1]? = some row at hrow
          simpa [parentRows, as, ps, c, vi] using hrow
        have he : c = cn := by simp [c, hcn]
        have hlength : as.length = c.entries.length := (hrow' ▸ hl).trans (he ▸ rfl)
        exact row_shift (k := k) rfl hvlen hplen zero (t+1) vi 0 t c.entries hlength
    rw [Nat.add_succ, parentRows, foot, parentRows.eq_2]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.append_cancel_left_eq]
    have cg : (pre ++ cols)[k+n]?.getD .nil = c := by rw [shifted_get k rfl n]
    have vg : all[k+n]?.getD [] = vi := by rw [show all = pv ++ old from rfl, shifted_get k hvlen]
    simpa only [cg, vg] using congrArg (fun row => [row]) adjust

private theorem crossing_shift (r k : Nat) (ts pre : List (Option Vertical)) (h : pre.length = k)
    (pos : Vertical) (vs : List Vertical) (as : List Addr) :
    firstCrossing (k+r) (pre ++ ts) pos vs (as.map (shifted k)) =
      firstCrossing r ts pos vs as := by
  induction vs generalizing pos as with
  | nil => rfl
  | cons top vs ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      obtain ⟨p,j⟩ := a
      simp only [List.map_cons, shifted, firstCrossing, Nat.add_lt_add_iff_left,
        shifted_get k h p, ih top as]

private theorem thresholdRow_shift (r k i : Nat) (ts pre : List (Option Vertical)) (h : pre.length = k)
    (b : Vertical) (vi : List Vertical) (as : List Addr) :
    thresholdRow (k+r) (k+i) b (pre ++ ts) vi (as.map (shifted k)) =
      thresholdRow r i b ts vi as := by
  simp [thresholdRow, crossing_shift r k ts pre h]

private def early (k : Nat) : List (Option Vertical) := List.replicate k (some [])

private theorem earlyRows (vs : List (List Vertical)) (ps : List (List Addr)) (r : Nat)
    (b : Vertical) (k : Nat) (hr : k ≤ r) :
    thresholdRows vs ps r b k = some (early k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < r := by omega
    rw [thresholdRows, ih (by omega)]
    simp [thresholdRow, hlt, early, List.replicate_succ']

private theorem thresholdRows_shift {vp : List (List Vertical)} {pp : List (List Addr)}
    (k : Nat) (hv : vp.length = k) (hp : pp.length = k) (vs : List (List Vertical))
    (ps : List (List Addr)) (r : Nat) (b : Vertical) (n : Nat) :
    thresholdRows (vp ++ vs) (pp ++ ps.map (List.map (shifted k))) (k+r) b (k+n) =
      (thresholdRows vs ps r b n).map (early k ++ ·) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, earlyRows _ _ _ _ k (by omega)]
    simp [thresholdRows]
  | succ n ih =>
    rw [Nat.add_succ, thresholdRows, ih, thresholdRows.eq_2]
    cases ht : thresholdRows vs ps r b n with
    | none => simp
    | some ts =>
      have hp' : ((pp ++ ps.map (List.map (shifted k)))[k+n]?).getD [] =
          ((ps[n]?).getD []).map (shifted k) := by
        rw [parent_get hp]; cases ps[n]? <;> rfl
      have prelen : (early k).length = k := by simp [early]
      simp [shifted_get k hv n, hp', thresholdRow_shift r k n ts _ prelen, List.append_assoc]
      cases thresholdRow r n b ts (vs[n]?.getD []) (ps[n]?.getD []) <;> rfl

theorem Expr.columns_append (p x : Expr) : (p.append x).columns = p.columns ++ x.columns := by
  cases x with
  | nil => simp [columns]
  | snoc x c => simp [columns, columns_append p x, List.append_assoc]

theorem Expr.Regular.initial_zero {x : Expr} (h : x.Regular) (ne : x ≠ .nil) :
    x.columns[0]? = some Column.nil := by
  cases x with
  | nil => contradiction
  | snoc x c =>
    by_cases hn : x = .nil
    · obtain rfl := h.2.1 hn
      subst x; rfl
    · have hx := Expr.Regular.initial_zero h.1 hn
      have lw := (List.getElem?_eq_some_iff.mp hx).1
      simpa [columns, List.getElem?_append, lw] using hx

private def shiftedData (k : Nat) (d : SuccessorData) : SuccessorData :=
  ⟨k+d.root, d.offset, early k ++ d.thresholds⟩

private theorem prepare_shift (p x : Expr) (last : Column) {data : SuccessorData}
    (positive : PositiveColumns (x.columns ++ [last])) (zero : x.columns[0]? = some Column.nil)
    (out : successorData x last = some data) :
    successorData (p.append x) last = some (shiftedData p.columns.length data) := by
  let pre := p.columns
  let k := pre.length
  let cols := x.columns ++ [last]
  let n := x.columns.length
  let old := cols.map columnVerticals
  let pv := pre.map columnVerticals
  let all := pv ++ old
  let pp := parentRows (pre ++ cols) all k
  let ps := parents cols old
  let j := last.entries.length - 1
  have hvlen : pv.length = k := List.length_map ..
  have hplen : pp.length = k := parentRows_length ..
  have hcols : (p.append x).columns ++ [last] = pre ++ cols := by
    simp [Expr.columns_append, pre, cols, List.append_assoc]
  have hlen : (p.append x).columns.length = k+n := by simp [Expr.columns_append, k, n, pre]
  have hs : parents (pre ++ cols) all = pp ++ ps.map (List.map (shifted k)) := by
    have zp : 0 < x.columns.length := (List.getElem?_eq_some_iff.mp zero).1
    have z : cols[0]? = some Column.nil := by simpa [cols, List.getElem?_append, zp] using zero
    simpa [parents, pp, all, old, pv, ps, k, List.length_append] using
      parentRows_shift pre cols positive z cols.length (Nat.le_refl _)
  change (do
    let (r, _) ← (← ps[n]?)[j]?
    let base := before (← old[n]?) j
    let off := columnSub last (← cols[r]?)
    let ts ← ascensionThreshold old ps r base
    pure (SuccessorData.mk r off ts)) = some data at out
  obtain ⟨as, has, out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨⟨r,jp⟩, hroot, out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨v, hv, out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨c, hc, out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨ts, ht, out⟩ := Option.bind_eq_some_iff.mp out
  obtain rfl : SuccessorData.mk r (columnSub last c) ts = data := Option.some.inj out
  have has' : (parents (pre ++ cols) all)[k+n]? = some (as.map (shifted k)) := by
    rw [hs, parent_get hplen, has]; rfl
  have hr' : (as.map (shifted k))[j]? = some (k+r,jp) := by simp [List.getElem?_map, hroot, shifted]
  have hv' : all[k+n]? = some v := (shifted_get k hvlen _).trans hv
  have hc' : (pre ++ cols)[k+r]? = some c := (shifted_get k rfl _).trans hc
  have ht' : ascensionThreshold all (parents (pre ++ cols) all) (k+r) (before v j) =
      some (early k ++ ts) := by
    have hh := thresholdRows_shift k hvlen hplen old ps r (before v j) old.length
    change thresholdRows old ps r (before v j) old.length = some ts at ht
    rw [ascensionThreshold, hs, show all.length = k+old.length by simp [all, hvlen], hh, ht]
    rfl
  simp [successorData, hcols, hlen, show (pre ++ cols).map columnVerticals = all from List.map_append ..,
    has', ← show j = last.entries.length-1 from rfl, hr', hv', hc', ht', shiftedData]
  exact ⟨rfl, rfl⟩

private theorem copied_shift (p x : Expr) (d : SuccessorData) (w : Nat) :
    copiedBlock (p.append x) (shiftedData p.columns.length d) w = copiedBlock x d w := by
  let k := p.columns.length
  have hl : (early k).length = k := by simp [early]
  simp only [copiedBlock, shiftedData, Expr.columns_append, List.length_append, Nat.add_sub_add_left]
  congr 1
  funext i
  rw [Nat.add_assoc, shifted_get k rfl _, shifted_get k hl _]
  rfl

private theorem append_fold (p x : Expr) (cs : List Column) :
    cs.foldl Expr.snoc (p.append x) = p.append (cs.foldl Expr.snoc x) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (x.snoc c)

private theorem blocks_shift (p x : Expr) (d : SuccessorData) (i : Nat) :
    appendBlocks (p.append x) (shiftedData p.columns.length d) i =
      (appendBlocks x d i).map p.append := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [appendBlocks, ih, appendBlocks.eq_2]
    cases h : appendBlocks x d n with
    | none => rfl
    | some y =>
      change appendBlock (p.append x) (shiftedData p.columns.length d) (n+1) (p.append y) =
        (appendBlock x d (n+1) y).map p.append
      simp only [appendBlock, copied_shift]
      cases h : copiedBlock x d (n+1) with
      | none => rfl
      | some cs => simpa using congrArg some (append_fold p y cs)

private theorem successor_shift (p x : Expr) (last : Column) (n : Nat)
    (positive : PositiveColumns (x.columns ++ [last])) (zero : x.columns[0]? = some Column.nil)
    {b : Expr} (out : expandSuccessor x last n = some b) :
    expandSuccessor (p.append x) last n = some (p.append b) := by
  obtain ⟨d, hd, ho⟩ := Option.bind_eq_some_iff.mp out
  have shifted := prepare_shift p x last positive zero hd
  simp [expandSuccessor, shifted, blocks_shift, ho]

/-- A literal leading zero insulates a nonempty regular suffix from every
column in the physical prefix. The equality holds at all finite indices,
with no regularity or accessibility assumption on the prefix. -/
theorem fs_append (p x : Expr) (hx : x.Regular) (hne : x ≠ .nil) (n : Nat) :
    fs (p.append x) n = (fs x n).map p.append := by
  cases x with
  | nil => contradiction
  | snoc x c =>
    cases c with
    | nil => rfl
    | snoc c v h =>
      by_cases ho : isOne h = true
      · obtain ⟨b, hb⟩ := fs_defined _ hx n
        have hsuccess : expandSuccessor x (c.snoc v h) n = some b := by simpa [fs, ho] using hb
        have ne : x ≠ .nil := fun he => Column.noConfusion (hx.2.1 he)
        have result := successor_shift p x _ n hx.positive (hx.1.initial_zero ne) hsuccess
        simpa [fs, ho, hsuccess] using result
      · simp only [Expr.append_snoc, fs, if_neg ho]
        cases fs h n <;> rfl

end TBMS.Native
