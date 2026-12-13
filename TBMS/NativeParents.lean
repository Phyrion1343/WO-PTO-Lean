import TBMS.Native

/-! The zero-column barrier in the original parent search. -/
namespace TBMS.Native

theorem columnVerticals_length (c : Column) : (columnVerticals c).length = c.entries.length := by
  let add := fun (vs : List Vertical) (e : Entry) =>
    vs ++ [verticalAdd (vs.getLast?.getD []) [e.2]]
  suffices ∀ (es : List Entry) (vs : List Vertical), (es.foldl add vs).length = vs.length + es.length by
    simpa [columnVerticals, add] using this c.entries []
  intro es
  induction es with
  | nil => simp
  | cons e es ih => intro vs; simp [ih, add]; omega

/-- On and to the right of zero column z, each previously computed row
has an address for every entry, all pointing left without crossing z. -/
def ParentWindow (cols : List Column) (vs : List (List Vertical))
    (ps : List (List Addr)) (z i : Nat) : Prop :=
  ∀ p, z ≤ p → p < i →
    ∃ (c : Column) (v : List Vertical) (as : List Addr),
      cols[p]? = some c ∧ vs[p]? = some v ∧ ps[p]? = some as ∧
      v.length = c.entries.length ∧ as.length = c.entries.length ∧
      ∀ a ∈ as, z ≤ a.1 ∧ a.1 < p

private theorem verticalParent_exists {pos : Vertical} {v : List Vertical} {as : List Addr}
    (hl : as.length = v.length) (hk : indexAfter v pos < v.length) :
    ∃ a, verticalParent pos as v = some a ∧ a ∈ as := by
  obtain ⟨w, hw, hwp⟩ := List.findIdx_lt_length.mp hk
  have hex : ∃ w ∈ v, (verticalCmp w pos != .lt) = true := by
    refine ⟨w, hw, ?_⟩
    cases hc : verticalCmp w pos <;> simp_all
  have hj : v.findIdx (fun x => verticalCmp x pos != .lt) < as.length := by
    rw [hl]; exact List.findIdx_lt_length_of_exists hex
  exact ⟨_, List.getElem?_eq_getElem hj, List.getElem_mem hj⟩

theorem seekParent_in_window {cols : List Column} {vs : List (List Vertical)} {ps : List (List Addr)}
    {z i : Nat} (base : cols[z]? = some .nil) (window : ParentWindow cols vs ps z i)
    (j value : Nat) (pos : Vertical) (positive : 0 < value) (fuel p : Nat)
    (hz : z ≤ p) (hp : p < i) (hf : p-z < fuel) :
    ∃ a, seekParent cols vs ps j value pos fuel (some p) = some a ∧ z ≤ a.1 ∧ a.1 < i := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨c, v, as, hc, hv, ha, vl, al, bounds⟩ := window p hz hp
    by_cases ne : c.entries = []
    · exact ⟨(p, 0), by simp [seekParent, hc, ne, positive], hz, hp⟩
    · have hzp : z < p := by
        by_cases heq : p = z
        · subst p
          have e : c = .nil := Option.some.inj (hc.symm.trans base)
          simp [e, Column.entries] at ne
        · omega
      let jp := if j = 0 then 0 else indexAfter v pos
      let next := if j = 0 then previous p else (verticalParent pos as v).map Prod.fst
      have equ : seekParent cols vs ps j value pos (fuel+1) (some p) =
          match c.entries[jp]? with
          | none => some (p,jp)
          | some e => if e.1 < value then some (p,jp) else
              seekParent cols vs ps j value pos fuel next := by
        rw [seekParent]
        cases hx : c.entries[jp]? <;>
          simp [hc, hv, ne, next, ha, ← show jp = (if j = 0 then 0 else indexAfter v pos) from rfl, hx]
      rw [equ]
      cases he : c.entries[jp]? with
      | none =>
        exact ⟨(p,jp), rfl, hz, hp⟩
      | some e =>
        by_cases ltval : e.1 < value
        · exact ⟨(p,jp), by simp [ltval], hz, hp⟩
        · by_cases hj : j = 0
          · subst j
            obtain ⟨k, hk⟩ : ∃ k, p = k+1 := ⟨p-1, by omega⟩
            subst p
            have cont := ih k (by omega) (by omega) (by omega)
            simpa [next, ltval, previous] using cont
          · have hjp := (List.getElem?_eq_some_iff.mp he).1
            have hidx : indexAfter v pos < v.length := by simpa [jp, hj, vl] using hjp
            obtain ⟨a, hab, hmem⟩ := verticalParent_exists (al.trans vl.symm) hidx
            have habs := bounds a hmem
            have cont := ih a.1 habs.1 (by omega) (by omega)
            simpa [next, hj, ltval, hab] using cont

theorem parentRow_in_window {cols : List Column} {vs : List (List Vertical)} {ps : List (List Addr)}
    {z i : Nat} (base : cols[z]? = some .nil) (window : ParentWindow cols vs ps z i)
    (vi : List Vertical) (j p : Nat) (hz : z ≤ p) (hp : p < i) (es : List Entry)
    (positive : ∀ e ∈ es, 0 < e.1) :
    let row := parentRow cols vs ps i vi j (some p) es
    row.length = es.length ∧ ∀ a ∈ row, z ≤ a.1 ∧ a.1 < i := by
  induction es generalizing j p with
  | nil => simp [parentRow]
  | cons e es ih =>
    obtain ⟨a, heard, lower, upper⟩ := seekParent_in_window base window j e.1
      (before vi j) (positive _ (by simp)) i p hz hp (by omega)
    obtain ⟨hl, bounds⟩ := ih (j+1) a.1 lower upper (fun t ht => positive t (by simp [ht]))
    simp [parentRow, heard, hl, lower, upper]
    exact fun x y => bounds (x,y)

@[simp] theorem parentRows_length (cols : List Column) (vs : List (List Vertical)) (i : Nat) :
    (parentRows cols vs i).length = i := by
  induction i with
  | zero => rfl
  | succ _ ih => simp [parentRows, ih]

def PositiveColumns (cols : List Column) : Prop :=
  ∀ c ∈ cols, ∀ e ∈ c.entries, 0 < e.1

theorem parentRows_window (cols : List Column) (positive : PositiveColumns cols)
    {z : Nat} (base : cols[z]? = some .nil) (i : Nat) (hi : i ≤ cols.length) :
    let vs := cols.map columnVerticals
    ParentWindow cols vs (parentRows cols vs i) z i := by
  let vs := cols.map columnVerticals
  change ParentWindow cols vs (parentRows cols vs i) z i
  induction i with
  | zero => intro p _ hp; omega
  | succ i ih =>
    have hprev := ih (by omega)
    intro p hz hp
    by_cases hpi : p < i
    · obtain ⟨c, v, as, hc, hv, ha, vl, al, bounds⟩ := hprev p hz hpi
      refine ⟨c, v, as, hc, hv, ?_, vl, al, bounds⟩
      simpa [parentRows, List.getElem?_append, hpi] using ha
    · have heq : p = i := by omega
      subst p
      have hil : i < cols.length := by omega
      let c := cols[i]
      have hc : cols[i]? = some c := List.getElem?_eq_getElem hil
      have hv : vs[i]? = some (columnVerticals c) := by simp [vs, List.getElem?_map, hc]
      let ps := parentRows cols vs i
      let row := parentRow cols vs ps i (columnVerticals c) 0 (previous i) c.entries
      refine ⟨c, columnVerticals c, row, hc, hv, ?_, columnVerticals_length _, ?_⟩
      · simp [parentRows, row, ps, hc, hv]
      · by_cases hiz : i = z
        · subst i
          have e : c = .nil := Option.some.inj (hc.symm.trans base)
          simp [row, e, Column.entries, parentRow]
        · obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
          exact parentRow_in_window base hprev _ _ k (by omega) (by omega) _
            (positive c (List.getElem_mem hil))

theorem parents_window (cols : List Column) (positive : PositiveColumns cols)
    {z : Nat} (base : cols[z]? = some .nil) :
    ParentWindow cols (cols.map columnVerticals) (parents cols (cols.map columnVerticals))
      z cols.length :=
  parentRows_window cols positive base _ (Nat.le_refl _)

end TBMS.Native
