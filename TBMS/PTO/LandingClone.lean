import TBMS.PTO.LandingRecord

namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}


theorem right_last (p : Expr) (d : Column) : p.columns.length < (p.snoc d).columns.length := by
  simp [Expr.columns]

variable {y : Expr}
theorem edge_common (h : OuterDomain M x) (g : OuterDomain M y)
    (r : b < x.columns.length) (s : b < y.columns.length)
    (eq : ∀ i, i ≤ b → ∀ t, fieldValue M x t i = fieldValue M y t i) :
    Edge M x t a b ↔ Edge M y t a b := by
  induction t using (show WellFounded ((· < ·) : Ordinal → Ordinal → Prop) from wellFounded_lt).induction generalizing a with
  | h t ih =>
    have old {i : Nat} : Prior M x t i b ↔ Prior M y t i b :=
      forall_congr' fun z => forall_congr' fun l => ih z l (a:=i)
    rw [edge_probe h r,edge_probe g s]
    apply and_congr_right
    intro ab
    rw [old,eq _ ab.le,eq _ le_rfl]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun l => by
      rw [old,eq _ l.le]

theorem edge_init (h : OuterDomain M (p.snoc d)) (g : OuterDomain M (p.snoc e))
    (s : b < p.columns.length) : Edge M (p.snoc d) t a b ↔ Edge M (p.snoc e) t a b :=
  edge_common h g (s.trans (right_last _ _)) (s.trans (right_last _ _)) fun _ l t =>
    (field_before M d t (l.trans_lt s)).trans (field_before M e t (l.trans_lt s)).symm

def Gap (M : HeightModel) (p : Expr) (b : Nat) :=
  b < p.columns.length ∧ ∀ m, b < m → m < p.columns.length → fieldValue M p 0 b < fieldValue M p 0 m

theorem gap (dom : OuterDomain M (p.snoc d)) (h : Edge M (p.snoc d) 0 b p.columns.length) :
    Gap M p b := by
  refine ⟨h.lt,?_⟩
  intro m l u
  have q := h.record dom l u (fun _ l => (not_lt_zero l).elim)
  rwa [field_before M d 0 h.lt,field_before M d 0 u] at q

theorem bottom_minimum (dom : OuterDomain M (p.snoc d)) (g : Gap M p b)
    (h : fieldValue M p 0 b < rows M d 0) : Edge M (p.snoc d) 0 b p.columns.length := by
  rw [edge_probe dom (right_last p d),field_before M d 0 g.1,field_last]
  exact ⟨g.1,fun _ l => (not_lt_zero l).elim,h,
    fun m l u _ => by rw [field_before M d _ u]; exact g.2 m l u⟩

theorem clone_last (adm : Admissible M) (dom : OuterDomain M (p.snoc d))
    (h : Edge M (p.snoc d) 0 b p.columns.length) :
    ∃ q, TransGen FiniteStep (p.snoc q) (p.snoc d) ∧ ∀ i, rows M q i = fieldValue M p i b := by
  have g := gap dom h
  have lt := h.values dom
  rw [field_before M d _ h.lt,field_last] at lt
  obtain ⟨e,v,path,zero,_,eq⟩ := set_value adm dom (Nat.succ_pos _) (Nat.succ_le_of_lt lt)
  have dom' := later adm dom path
  obtain ⟨s⟩ := end_spec adm dom'
  have min := bottom_minimum dom' g (eq.symm ▸ (Nat.lt_succ_self _))
  have root := root_at dom' s (zero.symm ▸ min) g.1 (by rw [zero,eq]; exact congrArg Nat.succ (field_at M 0 g.1))
  obtain ⟨q,z,_,f⟩ := first_copy dom' s
  refine ⟨q,?_,fun i => ?_⟩
  · rcases reflTransGen_iff_eq_or_transGen.mp path with k|k
    · exact k ▸ z
    · exact z.trans k
  rw [f _ (zero.le.trans zero_le),field_at M _ g.1]
  simp only [root]

theorem gap_high (dom : OuterDomain M (p.snoc d))
    (g : Gap M p b) (m : Nat) (l : b ≤ m) (r : m < p.columns.length)
    (h : Prior M (p.snoc d) t m p.columns.length) (bound : rows M d 0 ≤ fieldValue M p 0 b)
    (ht : rows M d t ≤ fieldValue M p t b) :
    rows M d t ≤ fieldValue M p t m := by
  by_cases z : t = 0
  · subst t
    rcases l.eq_or_lt with e|e
    · exact e ▸ ht
    exact ht.trans (g.2 _ e r).le
  have d0 := (h 0 (pos_iff_ne_zero.mpr z)).values dom
  rw [field_before M d 0 r,field_last] at d0
  rcases l.eq_or_lt with e|e
  · exact e ▸ ht
  exact ((g.2 _ e r).not_ge (d0.le.trans bound)).elim

theorem echo (src : OuterDomain M (p.snoc e)) (dst : OuterDomain M (p.snoc d))
    (g : Gap M p b) (l : a < b)
    (eq : ∀ i < t, rows M d i = fieldValue M p i b)
    (low : rows M d t ≤ fieldValue M p t b)
    (lt : fieldValue M p t a < rows M d t) :
    Edge M (p.snoc d) t a p.columns.length ↔ Edge M (p.snoc e) t a b := by
  induction t using (show WellFounded ((· < ·) : Ordinal → Ordinal → Prop) from wellFounded_lt).induction generalizing a with
  | h t ih =>
    have prior {u : Nat} (before : u < b) :
        Prior M (p.snoc d) t u p.columns.length ↔ Prior M (p.snoc e) t u b := by
      apply forall_congr'
      intro i
      apply forall_congr'
      intro it
      by_cases test : fieldValue M p i u < rows M d i
      · exact ih i it before (fun j h => eq j (h.trans it)) (eq i it).le test
      constructor
      · intro h
        have f := h.values dst
        rw [field_before M d _ (before.trans g.1),field_last] at f
        exact (test f).elim
      intro h
      have f := h.values src
      rw [field_before M e _ (before.trans g.1),field_before M e _ g.1] at f
      exact (test (f.trans_eq (eq i it).symm)).elim
    have fall : rows M d 0 ≤ fieldValue M p 0 b := by
      rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with h|h
      · exact h.symm ▸ low
      · exact (eq 0 h).le
    have left := l.trans g.1
    rw [edge_probe dst (right_last _ _),edge_probe src (g.1.trans (right_last _ _)),
      field_before M d _ left,field_last,field_before M e _ left,field_before M e _ g.1,prior l]
    constructor
    · rintro ⟨_,a,_,f⟩
      refine ⟨l,a,lt.trans_le low,?_⟩
      intro i ai ib q
      rw [field_before M e _ (ib.trans g.1),← field_before M d _ (ib.trans g.1)]
      exact f _ ai (ib.trans g.1) ((prior ib).mpr q)
    rintro ⟨_,r,_,f⟩
    refine ⟨left,r,lt,?_⟩
    intro i ai ib q
    rw [field_before M d _ ib]
    rcases lt_or_ge i b with l|l
    · have z := f _ ai l ((prior l).mp q)
      rwa [field_before M e _ ib] at z
    exact lt.trans_le (gap_high dst g i l ib q fall low)

end
end TBMS.PTO
