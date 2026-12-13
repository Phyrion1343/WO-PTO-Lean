import TBMS.PTO.LandingEdge

/-! Cutting the physical last column to any ordinal support, using only
native steps. The row offset need not have an external notation. -/
namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}

variable {p : Expr} {d e : Column} {v : Nat}

theorem last_stored (h : OuterDomain M (p.snoc d)) : StoredColumn M d.entries :=
  h.storage d (by simp [Expr.columns])

theorem later (adm : Admissible M) (h : OuterDomain M x)
    {y : Expr} (path : ReflTransGen FiniteStep y x) : OuterDomain M y :=
  h.descendant adm (native_copyStorage adm) path

theorem span_end (M : HeightModel) (e : Column) (v : Nat) (h : Expr) :
    span M (e.snoc v h).entries = span M e.entries + M.height h := by
  simp [span,Column.entries,wordHeight_append,wordHeight]

theorem span_one (adm : Admissible M) (e : Column) (v : Nat) :
    span M (e.snoc v one).entries = span M e.entries + 1 := by
  rw [span_end,adm.faithful _ adm.one_mem,rank_one]

theorem row_pos (h : StoredColumn M d.entries) :
    0 < rows M d t ↔ t < span M d.entries := by
  rw [← threshold_one_eq_span M d h,threshold_spec h (by decide : 0 < 1)]
  rfl

theorem before_end (_adm : Admissible M) (d : Column) (v : Nat)
    (ad : Admitted M (d.snoc v one).entries) :
    wordHeight M (before (columnVerticals (d.snoc v one)) d.entries.length) = span M d.entries := by
  rw [before_height M _ ad _ (by simp [Column.entries])]
  simp [span,entryStart,Column.entries]

theorem end_spec (adm : Admissible M) (dom : OuterDomain M (p.snoc (d.snoc v one))) :
    Nonempty (NativeSuccessorSpec M adm p d v) :=
  native_successor_spec M adm p d v dom.physical.admitted (dom.physical.agreement adm) dom.unit

theorem bad_start {adm : Admissible M} (dom : OuterDomain M (p.snoc (d.snoc v one)))
    (s : NativeSuccessorSpec M adm p d v) :
    sample (endpoints M (p.snoc (d.snoc v one))) ⟨s.bad,s.bad_lt⟩ = span M d.entries := by
  have ad := (last_stored dom).admitted
  have known := present_before M adm _ (show d.snoc v one ∈ (p.snoc (d.snoc v one)).columns by
    simp [Expr.columns]) ad d.entries.length
  have e := nativeGrid_start_at M adm _ _ known (s.bad_at ▸ s.bad_lt)
  simp only [sample,s.bad_at] 
  exact e.trans (before_end adm d v ad)

theorem first_copy {adm : Admissible M} (dom : OuterDomain M (p.snoc (d.snoc v one)))
    (s : NativeSuccessorSpec M adm p d v) :
    ∃ e, TransGen FiniteStep (p.snoc e) (p.snoc (d.snoc v one)) ∧
      (∀ i < span M d.entries, rows M e i = rows M (d.snoc v one) i) ∧
      (∀ i, span M d.entries ≤ i → rows M e i = rows M (p.columns[s.data.root]'(s.root_lt)) i) := by
  obtain ⟨f⟩ := firstCopy_of_spec adm p d v dom s
  obtain ⟨out,computed⟩ := fs_defined _ dom.regular 1
  obtain ⟨tail,shape⟩ := fs_one_first_copy s.input (List.getElem?_eq_getElem s.root_lt)
    (cut := s.cuts 0) (by simpa using (s.cut_spec 0 (Nat.sub_pos_of_lt s.root_lt)).1)
    s.nonempty computed
  let g := copyColumn (p.columns[s.data.root]'(s.root_lt)) s.data.offset (s.cuts 0) 1
  have eq : f.first = g := by
    have h := Option.some.inj (f.actual.symm.trans (computed.trans (congrArg some shape)))
    have pre (a : Expr) (cs : List Column) : (cs.foldl Expr.snoc a).columns = a.columns ++ cs := by
      induction cs generalizing a with
      | nil => simp
      | cons x xs ih => simp [ih,Expr.columns]
    have h' := congrArg Expr.columns h
    simp only [pre,Expr.columns,List.append_assoc,List.cons_append,List.nil_append,
      List.append_cancel_left_eq,List.cons.injEq] at h'
    exact h'.1
  have reg := fs_regular _ dom.regular _ f.actual
  have trimmed := finite_of_nodePath (erase_suffix_native Expr.Regular regular_progress
    (p.snoc f.first) f.suffix reg)
  refine ⟨_,TransGen.tail' trimmed (.finite _ _ 1 (by simp) f.actual),f.drop.before,?_⟩
  intro i l
  rw [eq]
  have ad := dom.storage _ (List.mem_append_left _ (List.getElem_mem s.root_lt))
  have e := profile_copyColumn M _ _ _ 1 ad.admitted s.offset_admitted (s.cut_admitted 0) i
  have b := s.root_cut.trans (before_end adm d v (last_stored dom).admitted)
  simpa [g,rows,b,not_lt_of_ge l] using e

theorem truncate (adm : Admissible M) (dom : OuterDomain M (p.snoc d))
    (l : t ≤ span M d.entries) :
    ∃ b, ReflTransGen FiniteStep (p.snoc b) (p.snoc d) ∧ span M b.entries = t ∧
      ∀ i < t, rows M b i = rows M d i := by
  have a := (dom.physical.accessible adm).transGen
  generalize h : p.snoc d = x at a
  induction a generalizing d with
  | intro x _ ih =>
    subst x
    rcases l.eq_or_lt with e|l
    · exact ⟨d,.refl,e.symm,fun _ _ => rfl⟩
    let D (b : Column) := OuterDomain M (p.snoc b)
    have step : ∀ q z, D q → FiniteStep (p.snoc z) (p.snoc q) → D z :=
      fun _ _ g e => later adm g (.single e)
    have copies : ∀ (c : Column) (v : Nat), D (c.snoc v one) → ∃ z, D z ∧
        TransGen FiniteStep (p.snoc z) (p.snoc (c.snoc v one)) ∧
        Drop M z (c.snoc v one) (span M c.entries) := by
      intro c v g
      obtain ⟨f⟩ := firstCopy_of_outerDomain adm p c v g
      have reg := fs_regular _ g.regular _ f.actual
      have trimmed := finite_of_nodePath (erase_suffix_native Expr.Regular regular_progress
        (p.snoc f.first) f.suffix reg)
      have path : TransGen FiniteStep (p.snoc f.first) (p.snoc (c.snoc v one)) :=
        TransGen.tail' trimmed (.finite _ _ 1 (by simp) f.actual)
      exact ⟨_,later adm g path.to_reflTransGen,path,f.drop⟩
    obtain ⟨e,β,g,path,b,drop⟩ := all_milestones adm p D (fun _ g => last_stored g)
      step copies t d dom (by rwa [threshold_one_eq_span _ _ (last_stored dom)])
    have low : t ≤ span M e.entries := by
      by_contra! short
      have p1 := (row_pos (last_stored dom)).mpr (short.trans l)
      rw [← drop.before _ (short.trans_le b),row_pos (last_stored g)] at p1
      exact lt_irrefl _ p1
    obtain ⟨z,w,h,f⟩ := ih _ path g low rfl
    exact ⟨_,w.trans path.to_reflTransGen,h,fun i l => (f _ l).trans (drop.before _ (l.trans_le b))⟩

end
end TBMS.PTO
