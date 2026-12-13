import TBMS.PTO.LandingChain
import TBMS.PTO.LandingPrefix

/-! Fixed seed and arbitrary finite reserves, using actual native expansions.
The zero-based offset 1 denotes the second physical row. -/
namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}

private theorem pay {y z : Expr} (pre : ReflTransGen FiniteStep y x)
    (l : y ≠ .nil) (N : Nat) (h : fs y N = some z) : TransGen FiniteStep z x := by
  have step : TransGen FiniteStep z y := .single (.finite _ _ N l h)
  rcases reflTransGen_iff_eq_or_transGen.mp pre with e|e
  · exact e ▸ step
  · exact step.trans e

theorem seed_chain (adm : Admissible M) {h : Expr} (ha : M.admits h) (reg : h.Regular)
    (l : t < M.height h) (N : Nat) :
    ∃ y, TransGen FiniteStep y (liftHeight h) ∧ OuterDomain M y ∧ y.columns.length = N+1 ∧
      ∀ a b i, a < b → b < y.columns.length → i < t → Edge M y i a b := by
  have dom : OuterDomain M (one.snoc (.snoc .nil 1 h)) := liftHeight_mem M adm ha reg
  have pos : 0 < rows M (.snoc .nil 1 h) t := (row_pos (last_stored dom)).mpr
    (by simpa [span_end,span,Column.entries,wordHeight] using l)
  obtain ⟨c,v,path,off,_⟩ := set_height adm dom pos
  have dh := later adm dom path
  obtain ⟨s⟩ := end_spec adm dh
  have wid : one.columns.length = 1 := rfl
  have root := s.root_lt
  obtain ⟨y,fsEq,len,_,chain⟩ := single_chain dh s (by omega) N
  have done := pay path (by simp) N fsEq
  refine ⟨y,done,later adm dom done.to_reflTransGen,by omega,?_⟩
  intro a b i ab rb sm
  exact chain a b i (by omega) ab rb (sm.trans_eq off.symm)

theorem reserve (adm : Admissible M) (dom : OuterDomain M x)
    (l : b = a+1) (e : Edge M x 1 a b) (N : Nat) :
    ∃ y, TransGen FiniteStep y x ∧ OuterDomain M y ∧ y.columns.length = b+N ∧
      (∀ c d i, d < b → Edge M x i c d → Edge M y i c d) ∧
      ∀ c d, a ≤ c → c < d → d < y.columns.length → Edge M y 0 c d := by
  obtain ⟨p,d,path,w,pre⟩ := truncate_cols dom e.right
  subst w
  have pd := later adm dom path
  have before := (edge_prefix pd dom pre (right_last _ _)).mpr e
  have pos := before.values pd
  rw [field_last] at pos
  obtain ⟨q,v,cut,row,same⟩ := set_height adm pd (Nat.zero_lt_of_lt pos)
  have pq := later adm pd cut
  have edge : Edge M (p.snoc (q.snoc v one)) 1 a p.columns.length := by
    refine (edge_till pd pq (right_last _ _) (right_last _ _) ?_).mp before
    intro j hj i hi
    rcases hj.eq_or_lt with rfl|u
    · rw [field_last,field_last,same i hi]
    · rw [field_before M _ i u,field_before M _ i u]
  obtain ⟨s⟩ := end_spec adm pq
  have l0 := ancestor_le_parent s.rootEdge
    (edge.exact ⟨s.bad,s.bad_lt⟩ ((bad_start pq s).trans row).le)
  have l1 := s.root_lt
  obtain ⟨y,fsEq,len,pref,chain⟩ := single_chain pq s (by omega) N
  have done := pay (cut.trans path) (by simp) N fsEq
  have dy := later adm dom done.to_reflTransGen
  refine ⟨y,done,dy,len,?_,?_⟩
  · intro c k i r h
    have old : p.columns <+: x.columns := List.IsPrefix.trans (List.prefix_append _ [d]) pre
    refine (edge_common dom dy h.right (by omega) ?_).mp h
    intro j hj u
    obtain ⟨left,le⟩ := old
    obtain ⟨right,re⟩ := pref
    simp only [fieldValue,← le,← re,List.getElem?_append_left (hj.trans_lt r)]
  · intro c k l2 ck bnd
    exact chain c k 0 (by omega) ck bnd (by rw [row]; exact zero_lt_one)

end
end TBMS.PTO
#print axioms TBMS.PTO.land
#print axioms TBMS.PTO.seed_chain
#print axioms TBMS.PTO.reserve
