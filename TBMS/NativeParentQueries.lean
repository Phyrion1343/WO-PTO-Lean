import TBMS.NativeParents

namespace TBMS.Native

/-- The parent prefix visible while computing column i agrees with every
later table at each physical index strictly below i. -/
theorem parentRows_lookup {cols : List Column} {vs : List (List Vertical)} {i n t : Nat}
    (hi : i ≤ n) (ht : t < i) : (parentRows cols vs n)[t]? = (parentRows cols vs i)[t]? := by
  induction hi with
  | refl => rfl
  | step h ih =>
    have bound := Nat.lt_of_lt_of_le ht h
    rw [parentRows, List.getElem?_append_left (by simpa only [parentRows_length] using bound), ih]

theorem parents_own_row {cols : List Column} {vs : List (List Vertical)} {i : Nat} (hi : i < cols.length) :
    (parents cols vs)[i]? = some (parentRow cols vs (parentRows cols vs i) i (vs[i]?.getD [])
      0 (previous i) (cols[i]?.getD .nil).entries) := by
  rw [parents, parentRows_lookup (i := i+1) hi (by omega), parentRows]
  simp

def rowCandidate (row : List Addr) (initial : Option Nat) : Nat → Option Nat
  | 0 => initial
  | j+1 => row[j]?.map Prod.fst

theorem parentRow_actual_search {cols : List Column} {vs : List (List Vertical)} {ps : List (List Addr)}
    (i : Nat) (vi : List Vertical) (j : Nat) (initial : Option Nat) (es : List Entry)
    (t : Nat) {e : Entry} (he : es[t]? = some e) {a : Addr}
    (ha : (parentRow cols vs ps i vi j initial es)[t]? = some a) :
    seekParent cols vs ps (j+t) e.1 (before vi (j+t)) i
      (rowCandidate (parentRow cols vs ps i vi j initial es) initial t) = some a := by
  induction es generalizing j initial t with
  | nil => simp at he
  | cons u es ih =>
    cases h : seekParent cols vs ps j u.1 (before vi j) i initial with
    | none => simp [parentRow, h] at ha
    | some q =>
      cases t with
      | zero =>
        have eq : u = e := by simpa using he
        have ea : q = a := by simpa [parentRow, h] using ha
        simpa [←eq,←ea,rowCandidate] using h
      | succ t =>
        have tail : (parentRow cols vs ps i vi (j+1) (some q.1) es)[t]? = some a := by
          simpa [parentRow, h] using ha
        have cont := ih (j+1) (some q.1) t he tail
        have cand : rowCandidate (parentRow cols vs ps i vi j initial (u::es)) initial (t+1) =
            rowCandidate (parentRow cols vs ps i vi (j+1) (some q.1) es) (some q.1) t := by
          cases t <;> simp [parentRow, h, rowCandidate]
        simpa only [cand, show j+(t+1) = j+1+t by omega] using cont

end TBMS.Native
