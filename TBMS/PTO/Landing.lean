import TBMS.PTO.LandingClone

/-! Internal landing on any chosen strict ancestor at a positive row
offset. Every intermediate move is a real finite expansion step. -/
namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}
variable {p : Expr} {d e : Column} {v : Nat}


structure Landing (M : HeightModel) (adm : Admissible M) (p : Expr)
    (d : Column) (t : Ordinal) (a b : Nat) where
  base : Column
  top : Nat
  path : TransGen FiniteStep (p.snoc (base.snoc top one)) (p.snoc d)
  dom : OuterDomain M (p.snoc (base.snoc top one))
  spec : NativeSuccessorSpec M adm p base top
  offset : span M base.entries = t
  root : spec.data.root = a
  lower : ∀ ⦃i m⦄, i < t → Edge M (p.snoc d) i m b →
    Edge M (p.snoc (base.snoc top one)) i m p.columns.length

theorem land (adm : Admissible M) (dom : OuterDomain M (p.snoc d)) (_pos : 0 < t)
    (ab : Edge M (p.snoc d) t a b) (bz : Edge M (p.snoc d) 0 b p.columns.length) :
    Nonempty (Landing M adm p d t a b) := by
  have g := gap dom bz
  have left := ab.lt.trans bz.lt
  obtain ⟨q,same,f⟩ := clone_last adm dom bz
  have lt := ab.values dom
  rw [field_before M d t left,field_before M d t bz.lt] at lt
  have l : fieldValue M p t a + 1 ≤ rows M q t := by rw [f]; exact lt
  obtain ⟨k,v,path,o,low,eq⟩ := set_value adm (later adm dom same.to_reflTransGen) (Nat.succ_pos _) l
  have h := later adm dom (path.trans same.to_reflTransGen)
  obtain ⟨spec⟩ := end_spec adm h
  have le : rows M (k.snoc v one) t ≤ fieldValue M p t b := by rw [eq]; exact lt
  have before (i) (l : i < t) : rows M (k.snoc v one) i = fieldValue M p i b :=
    (low i l).trans (f i)
  have active := (echo dom h g ab.lt before le (by rw [eq]; exact Nat.lt_succ_self _)).mpr ab
  have root := root_at h spec (o.symm ▸ active) left (by
    rw [o,eq]; exact congrArg Nat.succ (field_at M _ left))
  refine ⟨⟨k,v,?_,h,spec,o,root,?_⟩⟩
  · rcases reflTransGen_iff_eq_or_transGen.mp path with e|e
    · exact e.symm ▸ same
    · exact e.trans same
  intro i m it edge
  have q := edge.values dom
  rw [field_before M d i (edge.lt.trans bz.lt),field_before M d i bz.lt] at q
  exact (echo dom h g edge.lt (fun _ l => before _ (l.trans it)) (before i it).le
    (q.trans_eq (before i it).symm)).mpr edge

end
end TBMS.PTO

#print axioms TBMS.PTO.land

