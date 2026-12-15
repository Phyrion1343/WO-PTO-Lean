import OneYTruth.BareGap.Motion

/-! Logical inversion in both polarities, with a witness for each bounded quantifier. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}
variable {i j : Fin r} {s : Kind} {x : ℕ}
variable [WellFoundedLT (Dot (r+1) m)]
theorem Lose.posImp (l : T.Lose w (n+2)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : Charged w M) (h : T.At w true M v (p.imp q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u false (M.map f) (Store.map f v) p ∨
       T.At u true (M.map f) (Store.map f v) q) := by
  obtain ⟨u,f,a,j,y|y⟩ := l.step ok md b false p trivial
    ((le_max_left _ _).trans (Nat.le_of_succ_le h.size))
  · exact ⟨u,f,a,j.lower (Nat.le_succ _),.inl y⟩
  have o := a.ready ok
  have m' := a.mode md
  obtain ⟨z,g,c,k,t|t⟩ := j.step o m' (a.charged md b) false q trivial
    ((le_max_right _ _).trans (Nat.le_of_succ_le h.size))
  · have y' : T.At u true (M.map f) (Store.map f v) p := y
    exact (k.loss (discharge (c.mode m') (c.ready o)
      (c.at' m' o (a.at' md ok h)) ⟨c.at' m' o y',t⟩)).elim
  rw [Store.compose,show (M.map f).map g = M.map (g ∘ f) by cases M <;> rfl] at t
  exact ⟨z,_,a.trans c,k,.inr t⟩

theorem Lose.negImp (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : Charged w M) (h : T.At w false M v (p.imp q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true (M.map f) (Store.map f v) p ∧
      T.At u false (M.map f) (Store.map f v) q := by
  obtain ⟨u,f,a,j,y|y⟩ := l.step ok md b true (p.imp q) trivial h.size
  · exact (j.loss (clash y (a.at' md ok h))).elim
  exact ⟨_,_,a,j,y⟩

theorem Lose.posAll (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : Charged w M) (h : T.At w true M v (.all s x p))
    {y} (hy : Live w w.b s (K:=0) (r:=r) (m:=3) y) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true (M.map f) (Store.map f (put v s x y)) p := by
  obtain ⟨u,f,a,j,t|t⟩ := l.step (ok.write hy x) md b false p trivial (Nat.le_of_succ_le h.size)
  · rw [Store.write] at t
    exact (j.loss (discharge (a.mode md) (a.ready ok)
      (a.at' md ok h) ⟨_,a.name hy,t⟩)).elim
  exact ⟨_,_,a,j,t⟩

theorem Lose.negAll (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : Charged w M) (h : T.At w false M v (.all s x p)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧ ∃ y, Live u u.b s (K:=0) (r:=r) (m:=3) y ∧
      T.At u false (M.map f) (put (Store.map f v) s x y) p := by
  obtain ⟨u,f,a,j,t|t⟩ := l.step ok md b true (.all s x p) trivial h.size
  · exact (j.loss (clash t (a.at' md ok h))).elim
  exact ⟨_,_,a,j,t⟩

theorem Lose.posPair (l : T.Lose w (n+4)) (ok : Ready w w.b v)
    (h : T.At w true .outer v (p.both q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true .outer (Store.map f v) p ∧ T.At u true .outer (Store.map f v) q := by
  obtain ⟨u,f,a,j,h1|bot⟩ := l.posImp (M:=.outer) ok trivial trivial h
  · obtain ⟨_,_,c,k,hp,hq⟩ := j.negImp (M:=.outer) (a.ready ok) trivial trivial h1
    obtain ⟨_,_,e,y,q',_⟩ := k.negImp (M:=.outer) (c.ready (a.ready ok)) trivial trivial hq
    refine ⟨_,_,(a.trans c).trans e,y,?_⟩
    rw [← Store.compose,← Store.compose]
    exact ⟨e.at' (M:=.outer) trivial (c.ready (a.ready ok)) hp,q'⟩
  exact (j.loss (Holds.finish bot)).elim

theorem Lose.negPair (l : T.Lose w (n+5)) (ok : Ready w w.b v)
    (h : T.At w false .outer v (p.both q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u false .outer (Store.map f v) p ∨ T.At u false .outer (Store.map f v) q) := by
  obtain ⟨u,f,a,j,h1,_⟩ := l.negImp (M:=.outer) ok trivial trivial h
  obtain ⟨_,_,c,k,hp|hq⟩ := j.posImp (M:=.outer) (a.ready ok) trivial trivial h1
  · refine ⟨_,_,a.trans c,k.lower (Nat.le_add_right _ _),.inl ?_⟩
    rw [← Store.compose]
    exact hp
  obtain ⟨_,_,e,y,q'|bot⟩ := k.posImp (M:=.outer) (c.ready (a.ready ok)) trivial trivial hq
  · refine ⟨_,_,(a.trans c).trans e,y,.inr ?_⟩
    rw [← Store.compose,← Store.compose]
    exact q'
  exact (y.loss (Holds.finish bot)).elim

theorem Lose.bit {b : Prop} (l : T.Lose w n) (h : T.Holds w d (Tag.bit b)) :
    Claim.Signed d b := by
  cases d
  · intro e
    rw [Tag.bit_eq b e] at h
    exact l.loss (unit (startFinite (l.lower (Nat.zero_le _)).pay 1) h)
  apply Claim.pos.mpr
  by_contra e
  rw [Tag.bit_ne b e] at h
  exact l.loss h.finish

theorem Lose.legal {a : Aux.Keys 0 ℕ} (l : T.Lose w n)
    (h : T.At w d .outer v (.atom (.legal a))) : Claim.Signed d (Monotone (v.ord ∘ a)) :=
  l.bit h

theorem Lose.past {a b : Aux.Keys 0 ℕ} (l : T.Lose w n)
    (h : T.At w d .outer v (.atom (.past a b))) :
    Claim.Signed d (Monotone (v.ord ∘ a) ∧ toLex (v.ord ∘ a) < toLex (v.ord ∘ b)) :=
  l.bit h


end Kit

end OmegaY.PTO.Gap.Comp.Plane
