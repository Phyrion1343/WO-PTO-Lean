import OneYTruth.Gap.CompNat

namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


theorem Live.both (l : N.Live b (n+4) w) (ok : D.ok w v)
    (h : D.has w true v (p.both q)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      D.has u true (f.act v) p ∧ D.has u true (f.act v) q := by
  obtain ⟨_,_,a,j,e⟩ := l.notPos ok h
  obtain ⟨_,_,c,k,y,z⟩ := j.negArrow (a.ok ok) e
  obtain ⟨_,_,t,g,d⟩ := k.notNeg (c.ok (a.ok ok)) z
  exact ⟨_,_,(a.trans c).trans t,g,t.has (c.ok (a.ok ok)) y,d⟩

theorem Live.witness (l : N.Live b (n+4) w) (ok : D.ok w v)
    (h : D.has w true v (F.ex s i p)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      ∃ x, D.name u s x ∧ D.has u true (put (f.act v) s i x) p := by
  obtain ⟨_,_,a,j,e⟩ := l.notPos ok h
  obtain ⟨_,_,c,k,x,hx,z⟩ := j.negAll (a.ok ok) e
  have ok' := c.ok (a.ok ok)
  obtain ⟨_,_,t,g,d⟩ := k.notNeg (N.write ok' hx _) z
  rw [moved] at d
  exact ⟨_,_,(a.trans c).trans t,g,_,t.name ok' hx,d⟩

theorem Live.force (l : N.Live true (n+1) w) (ok : D.ok w v)
    (h : ∀ u f, N.Move true w u f → N.Live true n u →
      D.has u false (f.act v) p → D.win u) :
    ∃ u f, N.Move true w u f ∧ N.Live true n u ∧ D.has u true (f.act v) p := by
  by_contra no
  obtain ⟨u,f,a,j,t⟩ := l.budgeted ok false p trivial
    (fun u f a j z => (no ⟨u,f,a,j,z⟩).elim)
  exact j.loss (h u f a j t)

def dual : F K r m := F.all .num 0 ((F.atom (.mem 0 1)).iff (mem 0).neg)

structure Dual (N : Numeric D P) (w : W) (v : Vals R O) : Prop where
  ok : D.ok w v
  ext : v.real 0 = N.outside
  info : D.has w true v dual

variable {u : W} {f : Ren R O} {v' : Vals R O} {x : ℕ}

theorem Dual.push (a : N.Dual w v) (z : D.Push w u f) (e : f.real N.outside = N.outside) :
    N.Dual u (f.act v) :=
  ⟨z.ok a.ok,congrArg f.real a.ext |>.trans e,z.has a.ok a.info⟩

theorem Dual.move (a : N.Dual w v) (z : N.Move true w u f) : N.Dual u (f.act v) :=
  a.push z.toPush (z.stable rfl)

theorem Dual.make (a : N.Dual w v) (l : N.Live true (n+8) w)
    (e : v'.real 0 = v.real 1) (h : D.has w false v' (mem i)) :
    ∃ u f, N.Move true w u f ∧ N.Live true n u ∧ N.ticket u (v'.num i) := by
  let vx := put v .num 0 (v'.num i)
  have ok : D.ok w vx := N.write a.ok (N.num _ _) _
  have hm : D.has w false vx (.atom (.mem 0 1)) :=
    N.member (by simp [vx,put]) e h
  obtain ⟨_,_,z,j,b⟩ := l.inst a.ok a.info (N.num _ (v'.num i))
  obtain ⟨_,_,c,k,_,r⟩ := j.both (z.ok ok) b
  have m := z.trans c
  obtain ⟨_,_,t,g,y|y⟩ := k.arrow (m.ok ok) r
  · obtain ⟨_,_,s,d,hp⟩ := g.notNeg ((m.trans t).ok ok) y
    have mt := (m.trans t).trans s
    have ht := N.readTicket (mt.ok ok) (j := 0) (a.move mt).ext hp
    exact ⟨_,_,mt,d,by simpa [vx,put,Ren.act] using ht⟩
  exact (g.loss (N.invoke ((m.trans t).ok ok) ((m.trans t).has ok hm) y)).elim

theorem Dual.clash (a : N.Dual w v) (l : N.Live true 9 w)
    (e : v'.real 0 = v.real 1) (h : D.has w true v' (mem i))
    (tk : N.ticket w (v'.num i)) : False := by
  let vx := put v .num 0 (v'.num i)
  have ok : D.ok w vx := N.write a.ok (N.num _ _) _
  have hm : D.has w true vx (.atom (.mem 0 1)) :=
    N.member (by simp [vx,put]) e h
  obtain ⟨_,_,z,j,b⟩ := l.inst a.ok a.info (N.num _ (v'.num i))
  obtain ⟨_,_,c,k,r,_⟩ := j.both (z.ok ok) b
  have m := z.trans c
  obtain ⟨_,_,t,g,y|y⟩ := k.arrow (m.ok ok) r
  · exact g.loss (N.invoke ((m.trans t).ok ok) y ((m.trans t).has ok hm))
  obtain ⟨_,_,s,d,hp⟩ := g.notPos ((m.trans t).ok ok) y
  have mt := (m.trans t).trans s
  exact d.loss (N.issue (mt.ok ok) (j := 0) (i := 0) (a.move mt).ext
    (by simpa [vx,put,Ren.act] using mt.keep rfl _ tk) d.cost hp)

end Numeric
end OmegaY.PTO.Gap.Comp
