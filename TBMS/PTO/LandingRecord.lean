import TBMS.PTO.LandingGrid

namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}


def fieldValue (M : HeightModel) (x : Expr) (i : Ordinal) (a : Nat) : Nat :=
  rows M (x.columns[a]?.getD .nil) i

theorem field_at (M : HeightModel) {x : Expr} (i : Ordinal) (l : a < x.columns.length) :
    fieldValue M x i a = rows M x.columns[a] i := by
  simp [fieldValue,List.getElem?_eq_getElem l]

theorem field_last (M : HeightModel) (p : Expr) (d : Column) (i : Ordinal) :
    fieldValue M (p.snoc d) i p.columns.length = rows M d i := by
  simp [fieldValue,Expr.columns]

theorem field_before (M : HeightModel) (d : Column) (i : Ordinal) (l : a < p.columns.length) :
    fieldValue M (p.snoc d) i a = fieldValue M p i a := by
  simp [fieldValue,Expr.columns,List.getElem?_append_left l]

def Prior (M : HeightModel) (x : Expr) (t : Ordinal) (a b : Nat) :=
  ∀ i, i < t → Edge M x i a b

theorem prior_iff {s : Finset Ordinal} (dom : OuterDomain M x) (s0 : 0 ∉ s)
    (cover : endpoints M x ⊆ s) (j : Fin s.card) (eq : sample s j = t) :
    Prior M x t a b ↔ AncestorBelow (useGrid M s x) j.val a b := by
  constructor
  · intro g k l
    have e := sample_strict (j:=⟨k,l.trans j.isLt⟩) (k:=j) s0 l
    exact (g _ (e.trans_eq eq)).at_grid dom s0 cover ⟨k,l.trans j.isLt⟩ le_rfl
  intro g i l
  cases h : j.val with
  | zero =>
    have f : sample s j = 0 := by simp [sample,starts,h]
    exact (not_lt_zero (l.trans_eq (eq.symm.trans f))).elim
  | succ k =>
    have lk : k < j.val := by omega
    let k' : Fin s.card := ⟨k,lk.trans j.isLt⟩
    have f : sample s j = upper s k' := by
      simp only [sample,starts,List.getElem_ofFn]
      simp [h,k']
    exact edge_of_grid dom s0 cover k' (l.trans_eq (eq.symm.trans f)) (g _ lk)

theorem edge_probe (dom : OuterDomain M x) (right : b < x.columns.length) :
    Edge M x t a b ↔ a < b ∧ Prior M x t a b ∧ fieldValue M x t a < fieldValue M x t b ∧
      ∀ m, a < m → m < b → Prior M x t m b → fieldValue M x t a < fieldValue M x t m := by
  obtain ⟨s,z,g,_,j,eq,_⟩ := choose_grid M x x t
  have lt : b < (useGrid M s x).length := by rwa [grid_len]
  have less {i k : Nat} (h : i < k) (l : k ≤ b) :
      entryLess (useGrid M s x) j.val i k = true ↔ fieldValue M x t i < fieldValue M x t k := by
    have a := l.trans_lt right
    have b := h.trans a
    simp [entryLess,grid_eq (M:=M) (x:=x) eq a,grid_eq (M:=M) (x:=x) eq b,
      field_at M t a,field_at M t b]
  rw [edge_iff dom z g j eq,isAncestor_iff_ancestorBelow_and_recordMinimum lt (entry_dom _ _ _ j)]
  apply and_congr_right
  intro ab
  rw [prior_iff dom z g j eq,less ab le_rfl]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun m =>
    forall_congr' fun h => forall_congr' fun l => by rw [less h l.le,prior_iff dom z g j eq]

theorem Edge.values (e : Edge M x t a b) (dom : OuterDomain M x) :
    fieldValue M x t a < fieldValue M x t b := ((edge_probe dom e.right).mp e).2.2.1

theorem Edge.record (e : Edge M x t a b) (dom : OuterDomain M x)
    (l : a < c) (r : c < b) (p : Prior M x t c b) :
    fieldValue M x t a < fieldValue M x t c := ((edge_probe dom e.right).mp e).2.2.2 _ l r p

end
end TBMS.PTO

