import TBMS.PTO.LandingUnit

namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}

theorem single_chain {adm : Admissible M}
    (dom : OuterDomain M (p.snoc (d.snoc v one)))
    (s : NativeSuccessorSpec M adm p d v) (adj : p.columns.length = s.data.root+1) (N : Nat) :
    ∃ y, fs (p.snoc (d.snoc v one)) N = some y ∧ y.columns.length = p.columns.length+N ∧
      p.columns <+: y.columns ∧
      ∀ a b i, s.data.root ≤ a → a < b → b < y.columns.length → i < span M d.entries →
        Edge M y i a b := by
  obtain ⟨y,fsEq,cols⟩ := singleton_copy s adj N
  have len : y.columns.length = p.columns.length+N := by simp [cols]
  have dy := later adm dom (ReflTransGen.single (show FiniteStep y _ from
    .finite _ _ N (by simp) fsEq))
  let q := p.columns[s.data.root]'(s.root_lt)
  have ad := dom.storage q (List.mem_append_left _ (List.getElem_mem s.root_lt))
  have cut := s.root_cut.trans (before_end adm d v (last_stored dom).admitted)
  have field (i) (hi : i < span M d.entries) (k) (h : k ≤ N) :
      fieldValue M y i (s.data.root+k) = rows M q i + profile M s.data.offset i * k := by
    cases k with
    | zero =>
      simp [fieldValue,cols,List.getElem?_append_left s.root_lt,List.getElem?_eq_getElem s.root_lt,q]
    | succ k =>
      rw [show s.data.root+(k+1)=p.columns.length+k by omega]
      have c := profile_copyColumn M q s.data.offset (s.cuts 0) (k+1)
        ad.admitted s.offset_admitted (s.cut_admitted 0) i
      have lt : k < N := by omega
      simp [fieldValue,cols,List.getElem?_append_right (Nat.le_add_right p.columns.length k),
        List.getElem?_eq_getElem (show k < (List.range N).length by simpa),q]
      simpa [rows,cut,hi,q] using c
  refine ⟨y,fsEq,len,⟨_,cols.symm⟩,?_⟩
  intro a b i start ab bound small
  have next (c : Nat) (l : a ≤ c) (r : c+1 < y.columns.length) : Edge M y i c (c+1) := by
    apply adjacent dy rfl r
    intro j hj
    have low := hj.trans_lt small
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (start.trans l)
    rw [Nat.add_assoc,field j low k (by omega),field j low (k+1) (by omega),Nat.mul_succ]
    have inc := offset_pos dom s low
    omega
  induction b,ab using Nat.le_induction with
  | base => exact next _ le_rfl bound
  | succ k l ih => exact (ih (by omega)).trans (next _ (by omega) bound)

end
end TBMS.PTO
