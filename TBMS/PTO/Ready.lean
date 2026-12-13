import TBMS.PTO.Table
import TBMS.PTO.LandingSupply

/-! Simulation at a fixed seed, unlimited finite preparation, and renewal
of the marked point. All three operations produce strict native paths. -/
namespace TBMS.PTO.Fair
open Native Bands Geometry Relation Ordinal
noncomputable section

variable {L : Nat → Nat → Prop} [IsWellOrder Nat L] {M : HeightModel}
    {s : Stage L} {x y : Expr} {f : Nat → Nat} {m n t : Nat}

theorem first (adm : Admissible M) {h : Expr} (ha : M.admits h) (reg : h.Regular)
    (l : 2 + type L < M.height h) :
    ∃ W, TransGen FiniteStep W (liftHeight h) ∧ Ready M (start L) 1 W := by
  obtain ⟨W,path,dom,len,chain⟩ := seed_chain adm ha reg l 6
  let A := fun i : Nat => 2*i+1
  have height (q) : row L q < 2 + type L := add_lt_add_right (typein_lt_type L q) _
  have oneSmall := (row_one (L:=L) 0).trans (height 0)
  have publicEdge (q) : PTO.Edge M W (row L q) (A 0) (A 1) :=
    chain _ _ _ (by decide) (by rw [len]; decide) (height q)
  have table : Table M (start L) W A := by
    constructor
    · intro i j ij _
      dsimp [A]; omega
    · intro i j a b _ hj _ hb ab
      change j < 2 at hj
      exact chain _ _ _ ab (by dsimp [A]; omega) oneSmall
    · intro q i j g
      change q = 0 ∧ i = 0 ∧ j = 1 at g
      obtain ⟨rfl,rfl,rfl⟩ := g
      exact publicEdge _
    · exact publicEdge
  refine ⟨W,path,A,5,⟨table,dom,by change 1 < 2; decide,?_,?_⟩,
    chain 5 6 1 (by decide) (by omega) oneSmall⟩
  · intro i a hi ha
    change i < 2 at hi
    exact chain _ _ _ (by dsimp [A]; omega) (by omega) (zero_lt_one.trans oneSmall)
  · intro i hi
    exact chain _ _ _ (by dsimp [A]; omega) (by omega) oneSmall

theorem Marked.copy_table (T : Marked M s m x f t)
    (keep : ∀ ⦃i a b⦄, b < t → PTO.Edge M x i a b → PTO.Edge M y i a b) : Table M s y f := by
  refine ⟨T.sep,?_,?_,?_⟩
  · intro i j a b hi hj ha hb h
    exact keep (by have := T.bound hj; omega) (T.short hi hj ha hb h)
  · intro q i j g
    exact keep (Nat.lt_of_succ_lt (T.bound (s.good.valid g).2.2)) (T.facts g)
  · intro q
    exact keep (Nat.lt_of_succ_lt (T.bound (s.good.valid s.pulse).2.2)) (T.pub q)

theorem supply (adm : Admissible M) (R : Ready M s m x) (N : Nat) :
    ∃ V, TransGen FiniteStep V x ∧ Prepared M s m N V := by
  obtain ⟨f,t,T,e⟩ := R
  obtain ⟨V,path,dom,len,keep,chain⟩ := reserve adm T.dom rfl e (N+1)
  refine ⟨V,path,f,t,⟨T.copy_table (fun _ _ _ l => keep _ _ _ (by omega)),dom,T.mark,
    fun _ _ a b => keep _ _ _ (by omega) (T.floor a b),
    fun _ l => keep _ _ _ (by omega) (T.high l)⟩,by omega,?_⟩
  exact fun _ _ => chain _ _

theorem renew (adm : Admissible M) (P : Prepared M s m 0 x) (lt : n < m) :
    ∃ V, TransGen FiniteStep V x ∧ Ready M s n V := by
  obtain ⟨f,t,T,len,last⟩ := P
  have control := T.high le_rfl
  have bz := last (a:=t) (b:=t+1) le_rfl (by omega) (by omega)
  obtain ⟨V,C⟩ := split_columns adm T.dom (by omega) zero_lt_one control bz
  have cm := T.bound T.mark
  have ct : f m < t+1 := by omega
  refine ⟨V,C.path,f,t+1,⟨T.copy_table (fun _ _ _ l => C.left (by omega)),C.dom,
    lt.trans T.mark,?_,?_⟩,?_⟩
  · intro i a hi ha
    exact C.join zero_lt_one (T.floor hi ha)
  · intro i hi
    have im := hi.trans_lt lt
    have e : PTO.Edge M x 1 (f i) (f m) := T.short (a:=0) (b:=0) (im.trans T.mark)
      T.mark (by decide) (by decide) (T.toTable.lt im T.mark)
    have r := C.right ct e
    rwa [old_lt (T.toTable.lt im T.mark),old_cut ct] at r
  · have e : PTO.Edge M x 1 (f m) (f m+1) := T.short (a:=0) (b:=1)
      T.mark T.mark (by decide) le_rfl (by omega)
    have r := C.right (by omega) e
    rwa [old_cut ct,old_ge (Nat.le_succ _),
      show f m + 1 + (t+1-f m) = t+1+1 by omega] at r

end
end TBMS.PTO.Fair
#print axioms TBMS.PTO.Fair.first
#print axioms TBMS.PTO.Fair.supply
#print axioms TBMS.PTO.Fair.renew

