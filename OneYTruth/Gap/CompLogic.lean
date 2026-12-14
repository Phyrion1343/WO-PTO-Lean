import OneYTruth.Gap.CompLive

namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


theorem Live.arrow (l : N.Live b (n+2) w) (ok : D.ok w v)
    (r : D.has w true v (p.imp q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      (D.has u false (f.act v) p ∨ D.has u true (f.act v) q) := by
  by_contra h
  obtain ⟨u,f,a,k,t⟩ := l.budgeted ok false p trivial (by
    intro u f a k z
    obtain ⟨s,g,c,j,t⟩ := k.budgeted (a.ok ok) false q trivial (by
      intro s g c j e
      exact (h ⟨s,chain f g,a.trans c,j,.inr e⟩).elim)
    exact (j.loss (N.invoke (c.ok (a.ok ok)) (c.has (a.ok ok) (a.has ok r))
      ⟨c.has (a.ok ok) (show D.has u true (f.act v) p from z),t⟩)).elim)
  exact h ⟨u,f,a,k.lower (Nat.le_succ _),.inl t⟩

theorem Live.notPos (l : N.Live b (n+2) w) (ok : D.ok w v)
    (r : D.has w true v p.neg) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u false (f.act v) p := by
  obtain ⟨u,f,a,j,e|e⟩ := l.arrow ok r
  · exact ⟨u,f,a,j,e⟩
  exact (j.loss (N.no .bot id (a.ok ok) e)).elim

theorem Live.notNeg (l : N.Live b (n+1) w) (ok : D.ok w v)
    (r : D.has w false v p.neg) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u true (f.act v) p := by
  obtain ⟨u,f,a,j,e⟩ := l.opened ok (by trivial) r
  change D.has u true (f.act v) p ∧ _ at e
  exact ⟨u,f,a,j,e.1⟩

theorem Live.dbl (l : N.Live b (n+3) w) (ok : D.ok w v)
    (r : D.has w d v p.neg.neg) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u d (f.act v) p := by
  cases d
  · obtain ⟨_,_,a,j,e⟩ := l.notNeg ok r
    obtain ⟨_,_,c,k,t⟩ := j.notPos (a.ok ok) e
    exact ⟨_,_,a.trans c,k,t⟩
  obtain ⟨_,_,a,j,e⟩ := l.notPos ok r
  obtain ⟨_,_,c,k,t⟩ := j.notNeg (a.ok ok) e
  exact ⟨_,_,a.trans c,k,t⟩

theorem Live.negArrow (l : N.Live b (n+1) w) (ok : D.ok w v)
    (r : D.has w false v (p.imp q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      D.has u true (f.act v) p ∧ D.has u false (f.act v) q := by
  obtain ⟨u,f,a,j,e⟩ := l.opened ok (by trivial) r
  exact ⟨u,f,a,j,e⟩

theorem Live.negAll (l : N.Live b (n+1) w) (ok : D.ok w v)
    (r : D.has w false v (.all s i p)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      ∃ x, D.name u s x ∧ D.has u false (put (f.act v) s i x) p := by
  obtain ⟨u,f,a,j,e⟩ := l.opened ok (by trivial) r
  exact ⟨u,f,a,j,e⟩

def arr (p q : F K r m) := (p.both q.neg).neg
def univ (s : Kind) (i : ℕ) (p : F K r m) := (F.ex s i p.neg).neg

theorem Live.arrYes (l : N.Live b (n+8) w) (ok : D.ok w v)
    (r : D.has w true v (arr p q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      (D.has u false (f.act v) p ∨ D.has u true (f.act v) q) := by
  obtain ⟨_,_,a,j,e⟩ := l.dbl (p := p.imp q.neg.neg) ok r
  obtain ⟨_,_,c,k,e|e⟩ := j.arrow (a.ok ok) e
  · exact ⟨_,_,a.trans c,k.lower (Nat.le_add_right _ _),.inl e⟩
  obtain ⟨_,_,t,l,z⟩ := k.dbl (c.ok (a.ok ok)) e
  exact ⟨_,_,(a.trans c).trans t,l,.inr z⟩

theorem Live.arrNo (l : N.Live b (n+7) w) (ok : D.ok w v)
    (r : D.has w false v (arr p q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      D.has u true (f.act v) p ∧ D.has u false (f.act v) q := by
  obtain ⟨_,_,a,j,e⟩ := l.dbl (p := p.imp q.neg.neg) ok r
  obtain ⟨_,_,c,k,y,e⟩ := j.negArrow (a.ok ok) e
  obtain ⟨_,_,t,l,z⟩ := k.dbl (c.ok (a.ok ok)) e
  exact ⟨_,_,(a.trans c).trans t,l,t.has (c.ok (a.ok ok)) y,z⟩
end Numeric
end OmegaY.PTO.Gap.Comp
