import TBMS.NativeParentIndex
import TBMS.NativeParentSearch
import TBMS.NativeParentQueries

/-! Identify each parent stored by the original physical-column algorithm
with the BMS parent at that entry's start on the finite endpoint grid. -/
namespace TBMS.Bands

open TBMS.Native TBMS.Geometry YesMetaZFC.BMS
noncomputable section

private abbrev AtColumn (M : HeightModel) (adm : Admissible M) (x : Expr) (i : Nat)
    (hi : i < x.columns.length) :=
  ∀ j, j < x.columns[i].entries.length → ∃ p a,
    ((parents x.columns (x.columns.map columnVerticals))[i]? >>= (·[j]?)) = some (p,a) ∧
    parent ((nativeGrid M adm x).index (before (columnVerticals x.columns[i]) j))
      (sourceMatrix M x) i = some p

private theorem persist (M : HeightModel) (adm : Admissible M) (x : Expr)
    (unit : ∀ k, UnitRow (sourceMatrix M x) k) (i : Nat) (hi : i < x.columns.length)
    (ad : Admitted M x.columns[i].entries) (j : Nat) (hj : j < x.columns[i].entries.length)
    (k p : Nat) (lo : (nativeGrid M adm x).index (before (columnVerticals x.columns[i]) j) ≤ k)
    (up : k < (nativeGrid M adm x).index (before (columnVerticals x.columns[i]) (j+1)))
    (edge : parent ((nativeGrid M adm x).index (before (columnVerticals x.columns[i]) j))
      (sourceMatrix M x) i = some p) : parent k (sourceMatrix M x) i = some p := by
  apply parent_of_constant_entry lo (unit _) (unit k) _ edge
  rw [sample_value_on_entry M adm x i hi ad j hj k lo up,
    sample_value_on_entry M adm x i hi ad j hj _ le_rfl (grid_entry_rise M adm x _
      (List.getElem_mem ..) ad j hj)]

private theorem gridSlot_bottom (M : HeightModel) (adm : Admissible M) (x : Expr)
    (c : Column) (hc : c ∈ x.columns) (ad : Admitted M c.entries) :
    gridSlot (nativeGrid M adm x) (columnVerticals c) 0 = 0 := by
  let vs := columnVerticals c
  by_cases h : c.entries.length = 0
  · have empty : vs = [] := List.length_eq_zero_iff.mp ((columnVerticals_length c).trans h)
    change gridSlot _ vs _ = _; rw [empty]; rfl
  · have len : 0 < vs.length := by simp [vs, columnVerticals_length]; omega
    have rise := grid_entry_rise M adm x c hc ad 0 (by omega)
    have l0 : (nativeGrid M adm x).index [] = 0 := (nativeGrid_bottom M adm x).2
    have r : 0 < (nativeGrid M adm x).index vs[0] := by
      simpa [before, ← show vs = columnVerticals c from rfl, List.getElem?_eq_getElem len, l0] using rise
    exact (List.findIdx_eq len).mpr ⟨decide_eq_true r, by simp⟩

private theorem pred_slot_live (G : EndpointGrid) (vs : List Vertical) (k : Nat)
    (hl : gridSlot G vs (k+1) < vs.length) : gridSlot G vs k < vs.length := by
  have yes : k+1 < G.index vs[gridSlot G vs (k+1)] := of_decide_eq_true (List.findIdx_getElem (w := hl))
  exact List.findIdx_lt_length_of_exists ⟨_, List.getElem_mem hl, decide_eq_true (by omega)⟩

/-- The non-strict lookup in verticalParent reads the predecessor band.
All earlier stored entries may be used as an induction hypothesis. -/
private theorem inherits_from_table (M : HeightModel) (adm : Admissible M) (x : Expr)
    (unit : ∀ k, UnitRow (sourceMatrix M x) k) (i : Nat) (hi : i ≤ x.columns.length)
    (ad : ∀ c ∈ x.columns, Admitted M c.entries)
    (prior : ∀ p (hp : p < i), AtColumn M adm x p (hp.trans_le hi))
    (pos : Vertical) (present : (nativeGrid M adm x).present pos)
    (k : Nat) (hk : (nativeGrid M adm x).index pos = k+1) (kh : k+1 < (endpoints M x).card)
    (p : Nat) (hp : p < i) (live : 0 < value (sourceMatrix M x) (k+1) p) :
    let vs := x.columns.map columnVerticals
    let ps := parentRows x.columns vs i
    ∃ a : Addr, (ps[p]? >>= fun pp => verticalParent pos pp (columnVerticals x.columns[p])) = some a ∧
      parent k (sourceMatrix M x) p = some a.1 := by
  let G := nativeGrid M adm x
  let c := x.columns[p]
  let vv := columnVerticals c
  have pc := hp.trans_le hi
  have mem : c ∈ x.columns := List.getElem_mem pc
  have ac := ad c mem
  have known := fun v (hv : v ∈ vv) => nativeGrid_stored M adm x mem ac hv
  have read := read_at_pos M adm x p pc ac present (hk ▸ kh)
  rw [hk] at read
  change (c.entries[indexAfter vv pos]?.map Prod.fst).getD 0 = _ at read
  rw [indexAfter_grid M adm x present vv known, hk] at read
  have liveNext : gridSlot G vv (k+1) < vv.length := by
    by_contra! h
    have bound : c.entries.length ≤ gridSlot G vv (k+1) := (columnVerticals_length c) ▸ h
    have gone := List.getElem?_eq_none bound
    rw [←read] at live
    change 0 < (c.entries[gridSlot G vv (k+1)]?.map Prod.fst).getD 0 at live
    simp [gone] at live
  let t := gridSlot G vv k
  have lt := pred_slot_live G vv k liveNext
  have ht : t < c.entries.length := (columnVerticals_length c) ▸ lt
  obtain ⟨q, a, addr, atStart⟩ := prior p hp t ht
  have ⟨lo, up⟩ := gridSlot_interval G (nativeGrid_bottom M adm x).2 vv k lt
  refine ⟨(q,a), ?_, persist M adm x unit p pc ac t ht k q lo up atStart⟩
  rw [← parentRows_lookup (cols := x.columns) (vs := x.columns.map columnVerticals) hi hp]
  change ((parents x.columns (x.columns.map columnVerticals))[p]? >>= _) = _
  cases hr : (parents x.columns (x.columns.map columnVerticals))[p]? with
  | none => simp [hr] at addr
  | some row =>
    change verticalParent pos row vv = some (q,a)
    rw [verticalParent_grid M adm x present vv known row hk]
    simpa [hr,t,G] using addr

private theorem lookup_in_search (M : HeightModel) (adm : Admissible M) (x : Expr) (q : Nat)
    (hq : q < x.columns.length) (ad : Admitted M x.columns[q].entries)
    (pos : Vertical) (pres : (nativeGrid M adm x).present pos)
    (j : Nat) (zeroRow : j = 0 → (nativeGrid M adm x).index pos = 0)
    (live : (nativeGrid M adm x).index pos < (endpoints M x).card) :
    entry? (sourceMatrix M x) q ((nativeGrid M adm x).index pos) = some
      ((x.columns[q].entries[if j = 0 then 0 else indexAfter (columnVerticals x.columns[q]) pos]?.map
        Prod.fst).getD 0) := by
  let c := x.columns[q]
  have mem : c ∈ x.columns := List.getElem_mem hq
  have raw := read_at_pos M adm x q hq ad pres live
  have current : entry? (sourceMatrix M x) q ((nativeGrid M adm x).index pos) =
      some (value (sourceMatrix M x) ((nativeGrid M adm x).index pos) q) := by
    rw [source_value M x _ _ hq live, source_entry M x _ _ hq live]
  rw [current, ← raw]
  by_cases zj : j = 0
  · have past := indexAfter_grid M adm x pres (columnVerticals c)
      (fun _ hv => nativeGrid_stored M adm x mem ad hv)
    rw [zeroRow zj, gridSlot_bottom M adm x c mem ad] at past
    simpa [zj] using congrArg (fun t : Nat => some ((c.entries[t]?.map Prod.fst).getD 0)) past
  · simp [zj]

theorem entryAgreement_of_unit (M : HeightModel) (adm : Admissible M) (x : Expr)
    (positive : PositiveColumns x.columns)
    (initial : x.columns ≠ [] → x.columns[0]? = some Column.nil)
    (ad : ∀ c ∈ x.columns, Admitted M c.entries)
    (unit : ∀ k, UnitRow (sourceMatrix M x) k) : EntryAgreement M adm x := by
  let G := nativeGrid M adm x
  let m := sourceMatrix M x
  let vs := x.columns.map columnVerticals
  let ps := parents x.columns vs
  intro i
  induction i using Nat.strongRecOn with
  | ind i outer =>
    intro hi
    let c := x.columns[i]
    let vv := columnVerticals c
    let priorPs := parentRows x.columns vs i
    let row := parentRow x.columns vs priorPs i vv 0 (previous i) c.entries
    have cmem : c ∈ x.columns := List.getElem_mem hi
    have ac := ad c cmem
    have hc : x.columns[i]? = some c := List.getElem?_eq_getElem hi
    have hv : vs[i]? = some vv := by simp [vs,List.getElem?_map,hc,vv]
    have own : ps[i]? = some row := by
      simpa [ps, row, priorPs, hc, hv] using (parents_own_row (vs := vs) hi)
    have nonempty : x.columns ≠ [] := fun e => by simp [e] at hi
    have all := parents_window x.columns positive (initial nonempty) i (by omega) hi
    obtain ⟨col,_,as,hcol,_,hh,_,l,_⟩ := all
    obtain rfl : col = c := Option.some.inj (hcol.symm.trans hc)
    have asEq : as = row := Option.some.inj (hh.symm.trans own)
    have rowlen : row.length = c.entries.length := asEq ▸ l
    intro j
    induction j using Nat.strongRecOn with
    | ind j inner =>
      intro hj
      change j < c.entries.length at hj
      let pos := before vv j
      let k := G.index pos
      let e := c.entries[j]
      have pres := present_before M adm x cmem ac j
      have valpos := positive c cmem e (List.getElem_mem hj)
      have rise := grid_entry_rise M adm x c cmem ac j hj
      have kl : k < (endpoints M x).card := rise.trans_le (nativeGrid_index_le M adm x _)
      have val : value m k i = e.1 := sample_value_on_entry M adm x i hi ac j hj k le_rfl rise
      have here : entry? m i k = some e.1 := by
        rw [← val, show value m k i = _ from source_value M x i k hi kl]
        exact source_entry M x i k hi kl
      obtain ⟨r, edge⟩ : ∃ r, parent k m i = some r := by
        cases he : parent k m i with
        | none =>
          have eq := unit k i
          change value m k i = _ at eq
          rw [val] at eq
          change e.1 = (parent k m i).elim 0 _ at eq
          simp [he] at eq
          omega
        | some r => exact ⟨_,rfl⟩
      have ir := parent_some_lt edge
      have zeroRow : j = 0 ↔ k = 0 := by
        constructor
        · intro h; subst j; exact (nativeGrid_bottom M adm x).2
        · intro h
          cases j with
          | zero => rfl
          | succ t =>
            have h' : G.index (before vv t) < k := grid_entry_rise M adm x c cmem ac t (by omega)
            omega
      obtain ⟨p, cand, pi, cursor⟩ : ∃ p, rowCandidate row (previous i) j = some p ∧
          p < i ∧ SearchCursor m k i r p := by
        cases j with
        | zero =>
          obtain ⟨q, eq⟩ : ∃ q, i = q+1 := ⟨i-1,by omega⟩
          refine ⟨q, ?_, by omega, by exact ⟨by omega,.inl (zeroRow.mp rfl)⟩⟩
          simp [rowCandidate,eq,previous]
        | succ t =>
          have ht : t < c.entries.length := by omega
          obtain ⟨p,a,hpa,he⟩ := inner t (by omega) ht
          have stored : row[t]? = some (p,a) := by
            change (ps[i]? >>= (·[t]?)) = _ at hpa
            simpa [own] using hpa
          have prevRise : G.index (before vv t) < k := grid_entry_rise M adm x c cmem ac t ht
          have kp : 0 < k := by omega
          have old := persist M adm x unit i hi ac t ht (k-1) p
            (by change G.index (before vv t) ≤ k-1; omega) (by change k-1 < k; omega) he
          exact ⟨p,by simp [rowCandidate,stored],parent_some_lt old,searchCursor_first kp edge old⟩
      have lookup (q : Nat) (hq : q < i) : ∃ (d : Column) (v : List Vertical),
          x.columns[q]? = some d ∧ vs[q]? = some v ∧ entry? m q k = some
          ((d.entries[if j = 0 then 0 else indexAfter v pos]?.map Prod.fst).getD 0) := by
        have qc := hq.trans hi
        have qget := List.getElem?_eq_getElem (l := x.columns) qc
        exact ⟨_,_,qget,by simp [vs,List.getElem?_map,qget],
          lookup_in_search M adm x q qc (ad _ (List.getElem_mem qc)) pos pres j zeroRow.mp kl⟩
      have inherited (q : Nat) (v : List Vertical) (hq : q < i) (hvq : vs[q]? = some v)
          (kp : 0 < k) (live : 0 < value m k q) : ∃ a : Addr,
          (priorPs[q]? >>= fun pp => verticalParent pos pp v) = some a ∧ parent (k-1) m q = some a.1 := by
        have qc := hq.trans hi
        have hqv : columnVerticals x.columns[q] = v := by
          simpa [vs,List.getElem?_map,List.getElem?_eq_getElem qc] using hvq
        subst v
        have hkp : k = (k-1)+1 := by omega
        exact inherits_from_table M adm x unit i hi.le ad (fun q hq => outer q hq (hq.trans hi))
          pos pres (k-1) hkp (hkp ▸ kl) q hq (hkp ▸ live)
      obtain ⟨a,actual⟩ := seekParent_simulates pos e.1 valpos zeroRow edge here lookup inherited p i pi
        (by omega) cursor
      have inrow : j < row.length := rowlen ▸ hj
      let addr := row[j]
      have stored : row[j]? = some addr := List.getElem?_eq_getElem inrow
      have code := parentRow_actual_search (cols := x.columns) (vs := vs) (ps := priorPs) i vv
        0 (previous i) c.entries j (List.getElem?_eq_getElem hj) stored
      change seekParent x.columns vs priorPs (0+j) e.1 (before vv (0+j)) i
        (rowCandidate row (previous i) j) = some addr at code
      simp only [Nat.zero_add, cand] at code
      have eq : addr = (r,a) := Option.some.inj (code.symm.trans actual)
      exact ⟨r,a,by change (ps[i]? >>= (·[j]?)) = _; simp [own,stored,eq],edge⟩

end
end TBMS.Bands
