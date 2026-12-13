import TBMS.PTO.Seam

namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS Fair
noncomputable section
variable {M : HeightModel} {x y : Expr} {a b c z : Nat} {t u : Ordinal}

structure Copied (M : HeightModel) (x y : Expr) (c b z : Nat) (t : Ordinal) : Prop where
  path : TransGen FiniteStep y x
  dom : OuterDomain M y
  size : y.columns.length = z+(z-c)
  left : ∀ ⦃i a d⦄, d < z → Edge M x i a d → Edge M y i a d
  right : ∀ ⦃i a d⦄, d < z → Edge M x i a d →
    Edge M y i (old c z a) (old c z d)
  join : ∀ ⦃i a⦄, i < t → Edge M x i a b → Edge M y i a z

theorem below_bad {s : Finset Ordinal} {j k : Fin s.card} (e : sample s k = t)
    (h : u < upper s j) (l : u < t) :
    ∃ m : Fin s.card, m.val ≤ j.val ∧ m.val < k.val ∧ u < upper s m := by
  by_cases f : j.val < k.val
  · exact ⟨j,le_rfl,f,h⟩
  have g : k.val ≠ 0 := by
    intro hy
    have : t = 0 := by simpa [sample,starts,hy] using e.symm
    exact (not_lt_of_ge zero_le) (l.trans_eq this)
  exact ⟨⟨k.val-1,by omega⟩,by simp only; omega,by simp only; omega,
    by simpa [sample,starts,g] using l.trans_eq e.symm⟩

theorem split_columns (adm : Admissible M) (dom : OuterDomain M x)
    (sz : x.columns.length = z+1) (pos : 0 < t) (cb : Edge M x t c b) (bz : Edge M x 0 b z) :
    ∃ y, Copied M x y c b z t := by
  cases x with
  | nil => simp [Expr.columns] at sz
  | snoc p d =>
    have eq : p.columns.length = z := by simpa [Expr.columns] using sz
    subst z
    obtain ⟨D⟩ := land adm dom pos cb bz
    let X := p.snoc (D.base.snoc D.top one)
    let S := endpoints M X
    let A := normalized M S X
    have raw : A.raw = matrixOf M X := normalized_raw M X D.dom.physical.admitted
      D.dom.regular.positive
    obtain ⟨y,hy,_⟩ := D.spec.square D.dom.physical.admitted 1
    have step : FiniteStep y X := finiteStep_iff_fs.mpr ⟨by simp [X],1,hy⟩
    have dy := D.dom.step adm (native_copyStorage adm) step
    obtain ⟨_,sub,_,square⟩ := physical_copy adm D.dom.physical hy
    let C : ExpansionContext A :=
      ⟨p.columns.length,D.spec.bad,c,by simp [A,X,Expr.columns],
      by rw [raw]; exact D.spec.maximal,by rw [raw]; exact D.spec.rootEdge.trans (congrArg some D.root)⟩
    have give {i : Ordinal} {a d : Nat} (j : Fin S.card) (high : i < upper S j)
        (P : isAncestor (A.expand 1).raw j.val a d = true) : Edge M y i a d := by
      change (A.expand 1).raw = _ at square
      rw [square] at P
      exact edge_of_grid dy (by simp [endpoints]) sub j high (untrim P)
    refine ⟨y,(TransGen.single step).trans D.path,dy,?_,?_,?_,?_⟩
    · have w := C.length_expand 1
      rw [square,width] at w
      simp only [C,ExpansionContext.blockLength] at w
      have := cb.lt.trans bz.lt
      omega
    · intro i a k l e
      obtain ⟨j,h,p⟩ := (edge_init dom D.dom l).mp e
      exact give j h (front C l (by rw [raw]; exact p))
    · intro i a k l e
      obtain ⟨j,h,p⟩ := (edge_init dom D.dom l).mp e
      exact give j h (shift_edge C l (by rw [raw]; exact p))
    · intro i a l e
      obtain ⟨j,h,p⟩ := D.lower l e
      obtain ⟨m,le,lt,hi⟩ := below_bad ((bad_start D.dom D.spec).trans D.offset) h l
      exact give m hi (across C lt (by rw [raw]; exact anc_lower le p))

end
end TBMS.PTO
#print axioms TBMS.PTO.split_columns
