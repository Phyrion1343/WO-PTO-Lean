import OneYTruth.Gap.CompLogical

namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]

theorem Lose.posPair (l : T.Lose w (n+4)) (ok : Ready w w.b v)
    (h : T.At w true .outer v (p.both q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true .outer (Store.map f v) p ∧ T.At u true .outer (Store.map f v) q := by
  obtain ⟨u,f,a,j,h1|bot⟩ := l.posImp (M:=.outer) ok trivial (.inl rfl) h
  · obtain ⟨_,_,c,k,hp,hq⟩ := j.negImp (M:=.outer) (a.ready ok) trivial (.inl rfl) h1
    obtain ⟨_,_,e,y,q',_⟩ := k.negImp (M:=.outer) (c.ready (a.ready ok)) trivial (.inl rfl) hq
    refine ⟨_,_,(a.trans c).trans e,y,?_⟩
    rw [← Store.compose,← Store.compose]
    exact ⟨e.at' (M:=.outer) trivial (c.ready (a.ready ok)) hp,q'⟩
  exact (j.loss (Holds.finish bot)).elim

theorem Lose.negPair (l : T.Lose w (n+5)) (ok : Ready w w.b v)
    (h : T.At w false .outer v (p.both q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u false .outer (Store.map f v) p ∨ T.At u false .outer (Store.map f v) q) := by
  obtain ⟨u,f,a,j,h1,_⟩ := l.negImp (M:=.outer) ok trivial (.inl rfl) h
  obtain ⟨_,_,c,k,hp|hq⟩ := j.posImp (M:=.outer) (a.ready ok) trivial (.inl rfl) h1
  · refine ⟨_,_,a.trans c,k.lower (Nat.le_add_right _ _),.inl ?_⟩
    rw [← Store.compose]
    exact hp
  obtain ⟨_,_,e,y,q'|bot⟩ := k.posImp (M:=.outer) (c.ready (a.ready ok)) trivial (.inl rfl) hq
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

theorem Lose.legal {a : Keys K ℕ} (l : T.Lose w n)
    (h : T.At w d .outer v (.atom (.legal a))) : Claim.Signed d (Monotone (v.ord ∘ a)) :=
  l.bit h

theorem Lose.past {a b : Keys K ℕ} (l : T.Lose w n)
    (h : T.At w d .outer v (.atom (.past a b))) :
    Claim.Signed d (Monotone (v.ord ∘ a) ∧ toLex (v.ord ∘ a) < toLex (v.ord ∘ b)) :=
  l.bit h

end OmegaY.PTO.Gap.Comp.Setup
