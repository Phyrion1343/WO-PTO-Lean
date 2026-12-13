import TBMS.PTO.Landing

/-! At an adjacent payment root, the copied block has length one.
All offsets strictly below the paid row increase along that row of copies. -/
namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}

theorem adjacent (dom : OuterDomain M x) (l : b = a+1) (r : b < x.columns.length)
    (inc : ∀ i ≤ t, fieldValue M x i a < fieldValue M x i b) : Edge M x t a b := by
  induction t using (show WellFounded ((· < ·) : Ordinal → Ordinal → Prop) from wellFounded_lt).induction with
  | h t ih =>
    exact (edge_probe dom r).mpr ⟨by omega,fun i hi => ih i hi (fun _ h => inc _ (h.trans hi.le)),
      inc _ le_rfl,fun m h g _ => by omega⟩

theorem offset_pos {adm : Admissible M} (dom : OuterDomain M (p.snoc (d.snoc v one)))
    (s : NativeSuccessorSpec M adm p d v) (hi : t < span M d.entries) :
    0 < profile M s.data.offset t := by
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
  have ad := dom.storage _ (List.mem_append_left _ (List.getElem_mem s.root_lt))
  have e := profile_copyColumn M _ _ _ 1 ad.admitted s.offset_admitted (s.cut_admitted 0) t
  have cut := s.root_cut.trans (before_end adm d v (last_stored dom).admitted)
  have first := f.drop.before t hi
  have high := start_lt_upper (endpoints M (p.snoc (d.snoc v one))) (by simp [endpoints])
    ⟨s.bad,s.bad_lt⟩
  have h : Edge M (p.snoc (d.snoc v one)) t s.data.root p.columns.length :=
    ⟨_,hi.trans ((bad_start dom s).symm.trans_lt high),direct_parent_isAncestor s.rootEdge⟩
  have less := h.values dom
  rw [field_before M _ t s.root_lt,field_at M _ s.root_lt,field_last,← first,eq] at less
  simp only [g,rows,e,cut,if_pos hi,Nat.mul_one] at less
  omega

theorem singleton_copy {adm : Admissible M}
    (s : NativeSuccessorSpec M adm p d v) (adj : p.columns.length = s.data.root+1) (N : Nat) :
    ∃ y, fs (p.snoc (d.snoc v one)) N = some y ∧
      y.columns = p.columns ++ (List.range N).map (fun k =>
        copyColumn (p.columns[s.data.root]'(s.root_lt)) s.data.offset (s.cuts 0) (k+1)) := by
  obtain ⟨y,hy,cols⟩ := assembledBlocks p s.data s.cuts s.nonempty
    (fun _ hi => (s.cut_spec _ hi).1) N
  have drop : p.columns.drop s.data.root = [p.columns[s.data.root]'(s.root_lt)] := by
    apply List.ext_getElem (by simp [adj])
    intro i _ j
    have : i = 0 := by simp at j; omega
    subst i
    simp
  refine ⟨y,?_,?_⟩
  · change expandSuccessor p (d.snoc v one) N = some y
    simp [expandSuccessor,s.input,hy]
  · rw [cols,drop]
    generalize List.range N = xs
    induction xs with
    | nil => simp
    | cons k ks ih =>
      simp only [List.append_cancel_left_eq] at ih
      rw [List.flatMap_cons,ih,List.map_cons]
      rfl

end
end TBMS.PTO
