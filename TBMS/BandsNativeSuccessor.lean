import TBMS.BandsNativeMasks
import TBMS.BandsNativeOffsets

/-! The native/BMS successor square on the finite partition by *all* stored
endpoints. The input conditions contain no facts about any child. -/
namespace TBMS.Bands

open TBMS.Native TBMS.Geometry YesMetaZFC.BMS

noncomputable section

theorem maximal_from_support (M : HeightModel) (adm : Admissible M) (pre : Expr)
    (c : Column) (v : Nat) (ad : ∀ d ∈ (pre.snoc (c.snoc v one)).columns, Admitted M d.entries)
    (r : Nat) :
    let x := pre.snoc (c.snoc v one)
    let l := c.snoc v one
    let grid := nativeGrid M adm x
    let b := grid.index (before (columnVerticals l) c.entries.length)
    parent b (sourceMatrix M x) pre.columns.length = some r →
      b < (endpoints M x).card ∧ maximalParentRow (sourceMatrix M x) = some b := by
  intro x l grid b edge
  let n := pre.columns.length
  have cols : x.columns = pre.columns ++ [l] := rfl
  have nvalid : n < x.columns.length := by simp [cols,n]
  have loc : x.columns[n] = l := by simp [cols,n]
  have mem : l ∈ x.columns := by simp [cols]
  have ac := ad l mem
  have len : l.entries.length = c.entries.length+1 := by simp [l, Column.entries]
  have hlast : l.entries[c.entries.length]'(by omega) = (v,one) := by simp [l,Column.entries]
  have known := present_before M adm x mem ac
  have next : grid.index (before (columnVerticals l) (c.entries.length+1)) = b+1 := by
    apply nativeGrid_adjacent M adm x ad (known _) (known _)
    rw [before_height M l ac _ (by omega), before_height M l ac _ (by omega),
      entryStart_succ M _ _ (by omega), hlast]
    rw [(adm.faithful one adm.one_mem).trans (rank_one _)]
  have below : b < (endpoints M x).card := by
    have bound := nativeGrid_index_le M adm x (before (columnVerticals l) (c.entries.length+1))
    change grid.index _ ≤ _ at bound
    rw [next] at bound
    exact bound
  refine ⟨below,?_⟩
  have gone {k : Nat} (after : b < k) (hk : k < (endpoints M x).card) :
      parent k (sourceMatrix M x) n = none := by
    cases h : parent k (sourceMatrix M x) n with
    | none => rfl
    | some found =>
      obtain ⟨a,z,_,ez,lt⟩ := parent_some_entry_lt h
      have endAt := (nativeGrid_start_lt M adm x _ (known (c.entries.length+1)) ⟨k,hk⟩).not.mpr
        (not_lt.mpr (show grid.index _ ≤ k from next ▸ after))
      have ge := le_of_not_gt endAt
      rw [before_height M l ac _ (by omega), ← len] at ge
      have zero := profile_past_end M l.entries _ ge
      rw [source_entry M x n k nvalid hk, loc, zero] at ez
      obtain rfl := Option.some.inj ez
      omega
  let q := sourceMatrix M x
  have width : q.length = n+1 := by simp [q,sourceMatrix,bandMatrix,cols,n]
  have lastCol : q[n]? = some (sampled M (starts (endpoints M x)) l) := by
    simp [q,sourceMatrix,bandMatrix,cols,n]
  change maximalParentRow q = some b
  unfold maximalParentRow
  rw [width]
  simp only [lastCol, Option.map_some, Option.getD_some, sampled,List.length_map,length_starts]
  apply greatestBelow?_eq_some_iff.mpr
  refine ⟨below,by simpa [q, n] using congrArg Option.isSome edge,?_⟩
  intro k hk choice
  by_contra! after
  simp [q, gone after hk] at choice

/-- The root, offset and cutoffs returned by the executable successor. -/
structure NativeSuccessorSpec (M : HeightModel) (adm : Admissible M) (pre : Expr)
    (c : Column) (v : Nat) where
  data : SuccessorData
  input : successorData pre (c.snoc v one) = some data
  root_lt : data.root < pre.columns.length
  nonempty : data.offset ≠ []
  offset_admitted : Admitted M data.offset
  offset_heads : data.offset.map Prod.snd = (c.snoc v one).entries.map Prod.snd
  cuts : Nat → Vertical
  cut_spec : ∀ i < pre.columns.length - data.root,
    data.thresholds[data.root+i]? = some (some (cuts i)) ∧
    (nativeGrid M adm (pre.snoc (c.snoc v one))).present (cuts i)
  cut_admitted : ∀ i h, h ∈ cuts i → M.admits h
  bad : Nat
  bad_at : bad = (nativeGrid M adm (pre.snoc (c.snoc v one))).index
    (before (columnVerticals (c.snoc v one)) c.entries.length)
  bad_lt : bad < (endpoints M (pre.snoc (c.snoc v one))).card
  root_cut : wordHeight M (cuts 0) =
    wordHeight M (before (columnVerticals (c.snoc v one)) c.entries.length)
  maximal : maximalParentRow (sourceMatrix M (pre.snoc (c.snoc v one))) = some bad
  rootEdge : parent bad (sourceMatrix M (pre.snoc (c.snoc v one))) pre.columns.length = some data.root
  active : ∀ i < pre.columns.length-data.root, ∀ j (hj : j < (endpoints M (pre.snoc (c.snoc v one))).card),
    (starts (endpoints M (pre.snoc (c.snoc v one))))[j]'(by simpa using hj) < wordHeight M (cuts i) ↔
      Active (sourceMatrix M (pre.snoc (c.snoc v one))) bad data.root j (data.root+i)
  delta : ∀ j (hj : j < (endpoints M (pre.snoc (c.snoc v one))).card), j < bad →
    let t := (starts (endpoints M (pre.snoc (c.snoc v one))))[j]'(by simpa using hj)
    profile M data.offset t = profile M (c.snoc v one).entries t -
      profile M pre.columns[data.root].entries t

theorem native_successor_spec (M : HeightModel) (adm : Admissible M) (pre : Expr)
    (c : Column) (v : Nat)
    (ad : ∀ d ∈ (pre.snoc (c.snoc v one)).columns, Admitted M d.entries)
    (agreement : EntryAgreement M adm (pre.snoc (c.snoc v one)))
    (unit : ∀ k, UnitRow (sourceMatrix M (pre.snoc (c.snoc v one))) k) :
    Nonempty (NativeSuccessorSpec M adm pre c v) := by
  let l := c.snoc v one
  let x := pre.snoc l
  let s := endpoints M x
  let n := pre.columns.length
  let j := c.entries.length
  let vb := before (columnVerticals l) j
  let G := nativeGrid M adm x
  let b := G.index vb
  let vs := x.columns.map columnVerticals
  let ps := parents x.columns vs
  have cols : x.columns = pre.columns ++ [l] := rfl
  have nvalid : n < x.columns.length := by simp [cols,n]
  have loc : x.columns[n] = l := by simp [cols,n]
  have mem : l ∈ x.columns := by simp [cols]
  have len : l.entries.length = j+1 := by simp [j,l,Column.entries]
  obtain ⟨r,a,plook,origin⟩ := agreement n nvalid j (by rw [loc,len];omega)
  rw [loc] at origin
  have edge : parent b (sourceMatrix M x) n = some r := origin
  have rlt : r < pre.columns.length := parent_some_lt edge
  have rvalid := rlt.trans nvalid
  have rootAt : x.columns[r] = pre.columns[r] := by simp [cols, List.getElem_append_left rlt]
  let rootCol := pre.columns[r]
  let off := columnSub l rootCol
  obtain ⟨below,maximal⟩ := maximal_from_support M adm pre c v ad r origin
  have known := present_before M adm x mem (ad l mem) j
  obtain ⟨ts,ths,masks⟩ := native_masks M adm pre l ad agreement unit r vb known below edge
    (by intro e; have := congrArg List.length e; simp [len] at this)
  let data : SuccessorData := ⟨r,off,ts⟩
  have src : successorData pre l = some data := by
    have vr : vs[n]? = some (columnVerticals l) := by simp [vs,cols,n]
    have cr : x.columns[r]? = some rootCol := by rw [List.getElem?_eq_getElem rvalid,rootAt]
    obtain ⟨row,hr,hj⟩ : ∃ row, ps[n]? = some row ∧ row[j]? = some (r,a) := by
      change (ps[n]? >>= (·[j]?)) = some (r,a) at plook
      cases h : ps[n]? <;> simp_all
    unfold successorData
    change (do
      let (r',_) ← (← ps[n]?)[l.entries.length-1]?
      let bad := before (← vs[n]?) (l.entries.length-1)
      let offset := columnSub l (← x.columns[r']?)
      let cuts ← ascensionThreshold vs ps r' bad
      pure (SuccessorData.mk r' offset cuts)) = some data
    simp [hr,len,hj,vr,cr,show ascensionThreshold vs ps r vb = some ts from ths,
      vb,data,off]
  have sub := native_offsets M adm x ad unit nvalid rvalid (loc ▸ len) (loc ▸ edge)
  rw [loc,rootAt] at sub
  obtain ⟨positive,correct⟩ := sub
  have nonempty : off ≠ [] := by
    simp [off,rootCol,columnSub_eq_map l pre.columns[r] positive]
    exact fun e => by have := congrArg List.length e; simp [len] at this
  have admOff : Admitted M off := by
    intro e he
    obtain ⟨_,v,hv⟩ := columnSub_entry l rootCol he
    exact ad l mem (v,e.2) hv
  let cut (i : Nat) := if i < n-r then (ts[r+i]?).join.getD [] else []
  have spec {i : Nat} (hi : i < n-r) : ts[r+i]? = some (some (cut i)) ∧ G.present (cut i) ∧
      ∀ k, Active (sourceMatrix M x) b r k (r+i) ↔ k < G.index (cut i) := by
    have hi' : r+i < x.columns.length := by omega
    obtain ⟨w,hw,ok,sem⟩ := masks (r+i) hi'
    have eq : cut i = w := by simp [cut,hi,hw]
    exact eq ▸ ⟨hw,ok,sem⟩
  have good {i k : Nat} (hi : i < n-r) (hk : k < (starts s).length) :
      (starts s)[k] < wordHeight M (cut i) ↔ Active (sourceMatrix M x) b r k (r+i) :=
    (nativeGrid_start_lt M adm x _ (spec hi).2.1 ⟨k,by simpa using hk⟩).trans ((spec hi).2.2 k).symm
  have rb : 0 < n-r := Nat.sub_pos_of_lt rlt
  have cutoff : G.index (cut 0) = b := by
    apply le_antisymm
    · by_contra! h
      exact absurd (((spec rb).2.2 b).mpr h).1 (lt_irrefl b)
    · by_contra! h
      exact lt_irrefl _ (((spec rb).2.2 (G.index (cut 0))).mp ⟨h,Or.inl (by simp)⟩)
  have sameHeight := nativeGrid_start_at M adm x (cut 0) (spec rb).2.1 (cutoff ▸ below)
  have rootHeight := nativeGrid_start_at M adm x vb known below
  have finEq : (⟨G.index (cut 0),by simpa [s,cutoff] using below⟩ : Fin (starts s).length) =
      ⟨b,by simpa [s] using below⟩ := Fin.ext cutoff
  have heightEq := congrArg (starts s).get finEq
  refine ⟨⟨data,src,rlt,nonempty,admOff,columnSub_heights l rootCol positive,cut,?_,?_,b,rfl,below,
    sameHeight.symm.trans (heightEq.trans rootHeight),maximal,
    edge,?_,correct⟩⟩
  · exact fun _ hi => ⟨(spec hi).1,(spec hi).2.1⟩
  · intro i h hh
    by_cases hi : i < n-r
    · exact (spec hi).2.1.1.1 h hh
    · simp only [cut,if_neg hi,List.not_mem_nil] at hh
  · exact fun _ hi _ hk => good hi (by simpa using hk)

/-- For every index the original native finite successor commutes with BMS
expansion on the complete labelled partition. -/
theorem NativeSuccessorSpec.square {M : HeightModel} {adm : Admissible M} {pre : Expr}
    {c : Column} {v : Nat} (cert : NativeSuccessorSpec M adm pre c v)
    (ad : ∀ d ∈ (pre.snoc (c.snoc v one)).columns, Admitted M d.entries) (m : Nat) :
    ∃ y, fs (pre.snoc (c.snoc v one)) m = some y ∧
      bandMatrix M (starts (endpoints M (pre.snoc (c.snoc v one)))) y.columns =
        expandRaw (sourceMatrix M (pre.snoc (c.snoc v one))) m := by
  let l := c.snoc v one
  let x := pre.snoc l
  let s := endpoints M x
  apply sampled_expandSuccessor M (starts s) pre l cert.data cert.input cert.bad cert.cuts
    cert.root_lt cert.nonempty cert.offset_admitted _ cert.cut_admitted
    (fun _ hi => (cert.cut_spec _ hi).1) cert.maximal cert.rootEdge _ _ m
  · intro d hd
    exact ad d (List.mem_append_left _ (List.mem_of_mem_drop hd))
  · intro i hi k hk
    rw [cert.active i hi k (by simpa using hk)]
    simp [Active,ascending,sourceMatrix,x,s,l]
  · intro i hi k hk on
    exact cert.delta k (by simpa using hk) ((cert.active i hi k (by simpa using hk)).mp on).1

theorem native_successor_square (M : HeightModel) (adm : Admissible M) (pre : Expr)
    (c : Column) (v : Nat)
    (ad : ∀ d ∈ (pre.snoc (c.snoc v one)).columns, Admitted M d.entries)
    (agreement : EntryAgreement M adm (pre.snoc (c.snoc v one)))
    (unit : ∀ k, UnitRow (sourceMatrix M (pre.snoc (c.snoc v one))) k) (m : Nat) :
    ∃ y, fs (pre.snoc (c.snoc v one)) m = some y ∧
      bandMatrix M (starts (endpoints M (pre.snoc (c.snoc v one)))) y.columns =
        expandRaw (sourceMatrix M (pre.snoc (c.snoc v one))) m :=
  (native_successor_spec M adm pre c v ad agreement unit).elim (fun spec => spec.square ad m)

end
end TBMS.Bands
