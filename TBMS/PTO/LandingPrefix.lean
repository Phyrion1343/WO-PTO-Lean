import TBMS.PTO.Landing

/-! Prefix restriction and the corresponding ancestor relations. -/
namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}

variable {y : Expr}

theorem unsnoc (h : 0 < x.columns.length) : ∃ (p : Expr) (d : Column), x = p.snoc d := by
  cases x with
  | nil => simp [Expr.columns] at h
  | snoc p d => exact ⟨p,d,rfl⟩

theorem cut_column (x : Expr) (l : b < x.columns.length) :
    ∃ (p : Expr) (d : Column) (cs : List Column), p.columns.length = b ∧ x = cs.foldl Expr.snoc (p.snoc d) := by
  match x with
  | .nil => simp [Expr.columns] at l
  | .snoc q e =>
    by_cases h : b = q.columns.length
    · exact ⟨q,e,[],h.symm,rfl⟩
    simp [Expr.columns] at l
    obtain ⟨p,d,cs,eq,r⟩ := cut_column q (by omega)
    exact ⟨p,d,cs ++ [e],eq,by rw [List.foldl_append,← r]; rfl⟩

theorem truncate_cols (dom : OuterDomain M x) (l : b < x.columns.length) :
    ∃ (p : Expr) (d : Column), ReflTransGen FiniteStep (p.snoc d) x ∧ p.columns.length = b ∧
      (p.snoc d).columns <+: x.columns := by
  obtain ⟨p,d,cs,eq,rfl⟩ := cut_column x l
  have pre (a : Expr) (cs : List Column) : (cs.foldl Expr.snoc a).columns = a.columns ++ cs := by
    induction cs generalizing a with
    | nil => simp
    | cons x xs ih => simp [ih,Expr.columns]
  exact ⟨p,d,finite_of_nodePath (erase_suffix_native Expr.Regular regular_progress
    (p.snoc d) cs dom.regular),eq,cs,(pre _ _).symm⟩

theorem edge_prefix (h : OuterDomain M x) (g : OuterDomain M y)
    (pre : x.columns <+: y.columns) (r : b < x.columns.length) :
    Edge M x t a b ↔ Edge M y t a b := by
  refine edge_common h g r (r.trans_le pre.length_le) ?_
  intro i l u
  obtain ⟨cs,e⟩ := pre
  simp only [fieldValue,← e,List.getElem?_append_left (l.trans_lt r)]

theorem edge_till (h : OuterDomain M x) (g : OuterDomain M y)
    (r : b < x.columns.length) (s : b < y.columns.length)
    (eq : ∀ i, i ≤ b → ∀ u ≤ t, fieldValue M x u i = fieldValue M y u i) :
    Edge M x t a b ↔ Edge M y t a b := by
  induction t using (show WellFounded ((· < ·) : Ordinal → Ordinal → Prop) from wellFounded_lt).induction generalizing a with
  | h t ih =>
    have old {i : Nat} : Prior M x t i b ↔ Prior M y t i b :=
      forall_congr' fun z => forall_congr' fun l => ih z l (a:=i)
        (fun j hj u hu => eq j hj u (hu.trans l.le))
    rw [edge_probe h r,edge_probe g s]
    apply and_congr_right
    intro ab
    rw [old,eq _ ab.le _ le_rfl,eq _ le_rfl _ le_rfl]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun l => by
      rw [old,eq _ l.le _ le_rfl]

end
end TBMS.PTO
