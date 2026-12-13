import TBMS.PTO.LandingValue

namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}

variable {s : Finset Ordinal} {y : Expr}

/-- A common finite grid may include any extra cut point. -/
theorem choose_grid (M : HeightModel) (x y : Expr) (t : Ordinal) :
    ∃ s : Finset Ordinal, 0 ∉ s ∧ endpoints M x ⊆ s ∧ endpoints M y ⊆ s ∧
      ∃ j : Fin s.card, sample s j = t ∧ t < upper s j := by
  let s := (insert t (insert (t+1) (endpoints M x ∪ endpoints M y))).erase 0
  have s0 : 0 ∉ s := by simp [s]
  have inc (u : Ordinal) (lt : 0 < u) (hu : u ∈ insert t (insert (t+1)
      (endpoints M x ∪ endpoints M y))) : u ∈ s := Finset.mem_erase.mpr ⟨lt.ne',hu⟩
  have endx : endpoints M x ⊆ s := fun {_} h =>
    inc _ (pos_iff_ne_zero.mpr (mem_endpoints.mp h).1) (by simp [h])
  have endy : endpoints M y ⊆ s := fun {_} h =>
    inc _ (pos_iff_ne_zero.mpr (mem_endpoints.mp h).1) (by simp [h])
  have low : t = 0 ∨ t ∈ s := by
    by_cases z : t = 0
    · exact .inl z
    exact .inr (inc t (pos_iff_ne_zero.mpr z) (by simp))
  have high : t+1 ∈ s := inc _ (lt_of_le_of_lt zero_le (Order.lt_succ t)) (by simp)
  have lt := (valid_boundary_lt s0 low (.inr high)).mp (Order.lt_succ t)
  obtain ⟨k,e⟩ := upper_of_mem high
  have f : boundaryIndex s t < s.card := by
    rw [← e,boundaryIndex_upper] at lt
    exact (Nat.le_of_lt_succ lt).trans_lt k.isLt
  have a := start_at_index s0 low f
  exact ⟨s,s0,endx,endy,⟨_,f⟩,a,a.symm.trans_lt (start_lt_upper _ s0 _)⟩

theorem sample_strict {j k : Fin s.card} (s0 : 0 ∉ s) (lt : j.val < k.val) :
    sample s j < sample s k := by
  have e : sample s k = upper s ⟨k.val-1,by omega⟩ := by
    simp [sample,starts,show k.val ≠ 0 by omega]
  rw [e]
  exact (start_lt_upper s s0 j).trans_le ((upper_increasing s).monotone
    (show j.val ≤ k.val-1 by omega))

def useGrid (M : HeightModel) (s : Finset Ordinal) (x : Expr) := bandMatrix M (starts s) x.columns

theorem grid_len (M : HeightModel) (s : Finset Ordinal) (x : Expr) :
    (useGrid M s x).length = x.columns.length := by simp [useGrid,bandMatrix]

theorem grid_eq {j : Fin s.card} (h : sample s j = t) (l : a < x.columns.length) :
    entry? (useGrid M s x) a j.val = some (rows M x.columns[a] t) :=
  h ▸ sampled_entry M l s j

theorem entry_dom (M : HeightModel) (x : Expr) (s : Finset Ordinal) (j : Fin s.card) :
    ∀ a < (useGrid M s x).length, ∃ v, entry? (useGrid M s x) a j.val = some v := by
  rw [grid_len]
  exact fun _ l => ⟨_,sampled_entry M l s j⟩

theorem edge_iff (dom : OuterDomain M x) (s0 : 0 ∉ s) (h : endpoints M x ⊆ s)
    (j : Fin s.card) (eq : sample s j = t) :
    Edge M x t a b ↔ isAncestor (useGrid M s x) j.val a b = true :=
  ⟨fun p => p.at_grid dom s0 h j eq.le,
    fun p => edge_of_grid dom s0 h j (eq.symm.trans_lt (start_lt_upper _ s0 _)) p⟩

theorem Edge.less (e : Edge M x t a b) (dom : OuterDomain M x)
    (l : b < x.columns.length := e.right) :
    rows M (x.columns[a]'(e.lt.trans l)) t < rows M x.columns[b] t := by
  obtain ⟨s,z,g,_,j,eq,_⟩ := choose_grid M x x t
  obtain ⟨v,w,p,q,d⟩ := ancestor_entries_lt ((edge_iff dom z g j eq).mp e)
  rw [grid_eq eq (e.lt.trans l)] at p
  rw [grid_eq eq l] at q
  exact (Option.some.inj p).trans_lt (d.trans_eq (Option.some.inj q).symm)

theorem root_at {adm : Admissible M} (dom : OuterDomain M (p.snoc (d.snoc v one)))
    (s : NativeSuccessorSpec M adm p d v) (e : Edge M (p.snoc (d.snoc v one)) (span M d.entries)
      a p.columns.length) (lt : a < p.columns.length)
    (eq : rows M (d.snoc v one) (span M d.entries) =
      rows M p.columns[a] (span M d.entries) + 1) : s.data.root = a := by
  have p' := e.exact ⟨s.bad,s.bad_lt⟩ (bad_start dom s).le
  rcases (isAncestor_iff_of_parent_some (ancestor:=a) s.rootEdge).mp p' with e|h
  · exact e.symm
  have high := start_lt_upper (endpoints M (p.snoc (d.snoc v one))) (by simp [endpoints])
    ⟨s.bad,s.bad_lt⟩
  have l : Edge M (p.snoc (d.snoc v one)) (span M d.entries) a s.data.root :=
    ⟨_,(bad_start dom s).symm.trans_lt high,h⟩
  have u := l.less dom
  simp only [Expr.columns, List.getElem_append_left lt,List.getElem_append_left s.root_lt] at u
  have r := unit_bad dom s
  dsimp only at r
  omega


end
end TBMS.PTO
