import TBMS.PTO.LandingFloor

namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}


theorem span_shape (adm : Admissible M) (ad : StoredColumn M d.entries)
    (h : span M d.entries = t+1) : ∃ (e : Column) (v : Nat), d = e.snoc v one ∧ span M e.entries = t := by
  cases d with
  | nil => exact False.elim (not_lt_zero ((Order.lt_succ t).trans_eq h.symm))
  | snoc e v b =>
    have g := ad.admitted (v,b) (by simp [Column.entries])
    rw [span_end] at h
    by_cases eq : b = one
    · subst b
      rw [adm.faithful _ adm.one_mem,rank_one] at h
      exact ⟨e,v,rfl,(Order.succ_injective (α:=Ordinal) h)⟩
    obtain ⟨cuts⟩ := adm.cuts b g eq
    have more : t < span M e.entries + M.height b := by rw [h]; exact Order.lt_succ _
    obtain ⟨n,hn⟩ : ∃ n, t < span M e.entries + wordHeight M (toVertical (cuts.child n)) := by
      by_cases lt : t < span M e.entries
      · exact ⟨0,lt.trans_le le_self_add⟩
      have ge := le_of_not_gt lt
      obtain ⟨n,hg⟩ := cuts_cofinal cuts (adm.faithful b g ▸ (Ordinal.sub_lt_of_le ge).mpr more)
      exact ⟨n,(Ordinal.sub_lt_of_le ge).mp hg⟩
    have below := cut_below cuts n
    rw [← adm.faithful _ g] at below
    have less := add_lt_add_right below (span M e.entries)
    rw [h] at less
    exact False.elim (hn.not_ge (Order.lt_succ_iff.mp less))

theorem set_height (adm : Admissible M) (dom : OuterDomain M (p.snoc d))
    (ht : 0 < rows M d t) :
    ∃ (c : Column) (v : Nat), ReflTransGen FiniteStep (p.snoc (c.snoc v one)) (p.snoc d)
      ∧ span M c.entries = t ∧ ∀ i ≤ t, rows M (c.snoc v one) i = rows M d i := by
  obtain ⟨b,w,e,f⟩ := truncate adm dom (Order.succ_le_iff.mpr ((row_pos (last_stored dom)).mp ht))
  obtain ⟨c,v,rfl,h⟩ := span_shape adm (last_stored (later adm dom w)) e
  exact ⟨c,v,w,h,fun _ l => f _ (Order.lt_succ_iff.mpr l)⟩

theorem unit_bad {adm : Admissible M} (dom : OuterDomain M (p.snoc (d.snoc v one)))
    (s : NativeSuccessorSpec M adm p d v) :
    let t := span M d.entries
    rows M (d.snoc v one) t = rows M (p.columns[s.data.root]'(s.root_lt)) t + 1 := by
  let x := p.snoc (d.snoc v one)
  have unit := dom.unit s.bad p.columns.length
  change value (sourceMatrix M x) s.bad p.columns.length =
    (parent s.bad (sourceMatrix M x) p.columns.length).elim 0 _ at unit
  rw [s.rootEdge] at unit
  have lt : p.columns.length < x.columns.length := by simp [x,Expr.columns]
  have ha : x.columns[s.data.root]'(s.root_lt.trans lt) = p.columns[s.data.root]'(s.root_lt) :=
    List.getElem_append_left s.root_lt
  have hb : x.columns[p.columns.length] = d.snoc v one := by simp [x,Expr.columns]
  have e := bad_start dom s
  change (starts (endpoints M x))[s.bad]'(by simp [s.bad_lt,x]) = _ at e
  simp only [Option.elim_some] at unit
  change value (sourceMatrix M x) s.bad p.columns.length = value (sourceMatrix M x) s.bad s.data.root + 1 at unit
  rw [source_value M x _ _ lt s.bad_lt,source_value M x _ _ (s.root_lt.trans lt) s.bad_lt,
    ha,hb,e] at unit
  exact unit

theorem set_value (adm : Admissible M) (dom : OuterDomain M (p.snoc d))
    {k : Nat} (positive : 0 < k) (lt : k ≤ rows M d t) :
    ∃ (c : Column) (v : Nat), ReflTransGen FiniteStep (p.snoc (c.snoc v one)) (p.snoc d) ∧
      span M c.entries = t ∧ (∀ i < t, rows M (c.snoc v one) i = rows M d i) ∧
      rows M (c.snoc v one) t = k := by
  generalize h : rows M d t = n
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    obtain ⟨c,v,w,e,f⟩ := set_height adm dom (positive.trans_le lt)
    rcases lt.eq_or_lt with eq|l
    · exact ⟨c,v,w,e,fun i a => f i a.le,(f _ le_rfl).trans eq.symm⟩
    have sub := later adm dom w
    obtain ⟨s⟩ := end_spec adm sub
    obtain ⟨q,r,old,root⟩ := first_copy sub s
    have u := unit_bad sub s
    dsimp only at u
    rw [e,f _ le_rfl,← root _ e.le] at u
    have path := r.to_reflTransGen.trans w
    obtain ⟨b,i,pb,bi,hb,x⟩ := ih (rows M q t) (by omega)
      (later adm dom path) (by omega) rfl
    exact ⟨b,i,pb.trans path,bi,fun a la =>
      (hb _ la).trans ((old _ (la.trans_eq e.symm)).trans (f _ la.le)),x⟩


end
end TBMS.PTO
