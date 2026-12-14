import OneYTruth.Gap.CompShift
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]

variable {s : Kind} {x : ℕ}

theorem Small.shift (h : T.Small M p) : T.Small (M.map f) p := by
  rcases h with rfl|z
  · exact .inl rfl
  exact .inr z

theorem Lose.posImp (l : T.Lose w (n+2)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : T.Small M (p.imp q)) (h : T.At w true M v (p.imp q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u false (M.map f) (Store.map f v) p ∨
       T.At u true (M.map f) (Store.map f v) q) := by
  obtain ⟨u,f,a,j,y|y⟩ := l.step ok md false p trivial
  · exact ⟨u,f,a,j.lower (Nat.le_succ _),.inl y⟩
  have o := a.ready ok
  have m' := a.mode md
  obtain ⟨z,g,c,k,t|t⟩ := j.step o m' false q trivial
  · have y' : T.At u true (M.map f) (Store.map f v) p := y
    exact (k.loss (discharge (c.mode m') (c.ready o) b.shift.shift
      (c.at' m' o (a.at' md ok h)) ⟨c.at' m' o y',t⟩)).elim
  rw [Store.compose,show (M.map f).map g = M.map (g ∘ f) by cases M <;> rfl] at t
  exact ⟨z,_,a.trans c,k,.inr t⟩

theorem Lose.negImp (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : T.Small M (p.imp q)) (h : T.At w false M v (p.imp q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true (M.map f) (Store.map f v) p ∧
      T.At u false (M.map f) (Store.map f v) q := by
  obtain ⟨u,f,a,j,y|y⟩ := l.step ok md true (p.imp q) trivial
  · exact (j.loss (clash b.shift y (a.at' md ok h))).elim
  exact ⟨_,_,a,j,y⟩

theorem Lose.posAll (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : T.Small M (.all s x p)) (h : T.At w true M v (.all s x p))
    {y} (hy : Live w w.b s (K:=K) (r:=r) (m:=m) y) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true (M.map f) (Store.map f (put v s x y)) p := by
  obtain ⟨u,f,a,j,t|t⟩ := l.step (ok.write hy x) md false p trivial
  · rw [Store.write] at t
    exact (j.loss (discharge (a.mode md) (a.ready ok) b.shift
      (a.at' md ok h) ⟨_,a.name hy,t⟩)).elim
  exact ⟨_,_,a,j,t⟩

theorem Lose.negAll (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : T.Small M (.all s x p)) (h : T.At w false M v (.all s x p)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧ ∃ y, Live u u.b s (K:=K) (r:=r) (m:=m) y ∧
      T.At u false (M.map f) (put (Store.map f v) s x y) p := by
  obtain ⟨u,f,a,j,t|t⟩ := l.step ok md true (.all s x p) trivial
  · exact (j.loss (clash b.shift t (a.at' md ok h))).elim
  exact ⟨_,_,a,j,t⟩

end OmegaY.PTO.Gap.Comp.Setup
