import TBMS.Bands
import TBMS.Native

namespace TBMS.Bands

open TBMS.Native YesMetaZFC.BMS

/-- Still to be visited: r is the desired parent, p is the current
candidate, and on a positive band both belong to the inherited chain. -/
def SearchCursor (m : BMSArray) (k i r p : Nat) : Prop :=
  r ≤ p ∧ (k = 0 ∨ (isAncestor m (k-1) p i = true ∧
    (r = p ∨ isAncestor m (k-1) r p = true)))

theorem searchCursor_first {m : BMSArray} {k i r p : Nat} (hk : 0 < k)
    (target : parent k m i = some r) (prev : parent (k-1) m i = some p) :
    SearchCursor m k i r p := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  have inherited := (parent_eq_some_iff.mp target).2.2.1
  simp only [parentEligible_succ_eq_entryLess, Bool.and_eq_true] at inherited
  have chain : isAncestor m (n+1-1) r i = true := inherited.1
  exact ⟨ancestor_le_parent prev chain, .inr ⟨direct_parent_isAncestor prev,
    (isAncestor_iff_of_parent_some prev).mp chain⟩⟩

theorem seekParent_simulates {cols : List Column} {vs : List (List Vertical)} {ps : List (List Addr)}
    {m : BMSArray} {k i j r : Nat} (pos : Vertical) (val : Nat) (vpos : 0 < val)
    (zeroRow : j = 0 ↔ k = 0) (target : parent k m i = some r)
    (here : entry? m i k = some val)
    (lookup : ∀ p, p < i → ∃ (c : Column) (v : List Vertical), cols[p]? = some c ∧
      vs[p]? = some v ∧ entry? m p k = some
      ((c.entries[if j = 0 then 0 else indexAfter v pos]?.map Prod.fst).getD 0))
    (inherited : ∀ p v, p < i → vs[p]? = some v → 0 < k → 0 < value m k p →
      ∃ a : Addr, (ps[p]? >>= fun pp => verticalParent pos pp v) = some a ∧
        parent (k-1) m p = some a.1)
    (p fuel : Nat) (hp : p < i) (bound : p-r < fuel) (cursor : SearchCursor m k i r p) :
    ∃ a, seekParent cols vs ps j val pos fuel (some p) = some (r,a) := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨c,v,hc,hv,entry⟩ := lookup p hp
    let idx := if j = 0 then 0 else indexAfter v pos
    have fld : (if j = 0 then 0 else indexAfter v pos) = idx := rfl
    let read := (c.entries[idx]?.map Prod.fst).getD 0
    change entry? m p k = some read at entry
    by_cases eq : p = r
    · subst p
      obtain ⟨lv,rv,hl,hr,lt⟩ := parent_some_entry_lt target
      have less : read < val := by
        rw [Option.some.inj (hl.symm.trans entry), Option.some.inj (hr.symm.trans here)] at lt
        exact lt
      by_cases empty : c.entries = []
      · exact ⟨0, by simp [seekParent, hc, empty, vpos]⟩
      · cases h : c.entries[idx]? with
        | none =>
          exact ⟨idx, by rw [seekParent]; simp [hc,hv,empty,fld,h]⟩
        | some e =>
          have small : e.1 < val := by simpa [read, h] using less
          exact ⟨idx, by rw [seekParent]; simp [hc,hv,empty,fld,h,small]⟩
    · have rp : r < p := Nat.lt_of_le_of_ne cursor.1 (Ne.symm eq)
      have fail : val ≤ read := by
        apply Nat.le_of_not_gt
        intro lt
        have e : entryLess m k p i = true := by simp [entryLess, entry, here, lt]
        have elig : parentEligible k m i p = true := by
          cases k with
          | zero => exact e
          | succ k =>
            have anc := (cursor.2.resolve_left (by omega)).1
            exact Bool.and_eq_true_iff.mpr ⟨anc, e⟩
        have maximal := (parent_eq_some_iff.mp target).2.2.2 p hp elig
        omega
      have positive : 0 < read := vpos.trans_le fail
      have live : ∃ e : Entry, c.entries[idx]? = some e := by
        cases h : c.entries[idx]? with
        | none => simp [read, h] at positive
        | some e => exact ⟨_,rfl⟩
      obtain ⟨e, he⟩ := live
      have empty : c.entries ≠ [] := fun h => by simp [h] at he
      have cannot : ¬ e.1 < val := by simpa [read, he] using (not_lt.mpr fail)
      have found (q : Nat) (hnext : (if j = 0 then previous p else
          (ps[p]? >>= fun pp => verticalParent pos pp v).map Prod.fst) = some q)
          (qc : SearchCursor m k i r q) (qp : q < p) :
          ∃ a, seekParent cols vs ps j val pos (fuel+1) (some p) = some (r,a) := by
        obtain ⟨a, h⟩ := ih q (by omega) (by omega) qc
        refine ⟨a, ?_⟩
        rw [seekParent]
        simp [hc, hv, empty, fld, he, cannot]
        rw [← h]
        congr 1
        simpa [Function.comp_def] using hnext
      by_cases jz : j = 0
      · have zero := zeroRow.mp jz
        obtain ⟨q,hq⟩ : ∃ q, p = q+1 := ⟨p-1, by omega⟩
        subst p
        exact found q (by simp [jz, previous]) ⟨by omega,.inl zero⟩ (by omega)
      · have kp : 0 < k := Nat.pos_of_ne_zero (fun h => jz (zeroRow.mpr h))
        have cur := cursor.2.resolve_left (by omega)
        have vv : 0 < value m k p := by simpa [value,entry] using positive
        obtain ⟨a,ha,hparent⟩ := inherited p v hp hv kp vv
        have contained := cur.2.resolve_left (Ne.symm eq)
        have qc : SearchCursor m k i r a.1 :=
          ⟨ancestor_le_parent hparent contained, .inr
            ⟨isAncestor_trans (direct_parent_isAncestor hparent) cur.1,
              (isAncestor_iff_of_parent_some hparent).mp contained⟩⟩
        exact found a.1 (by simp [jz, ha]) qc (parent_some_lt hparent)

end TBMS.Bands
