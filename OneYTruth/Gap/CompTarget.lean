import OneYTruth.Gap.CompDescend

namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


variable {Q : Presentation} (M : Numeric D Q.lt)

include M in
theorem target (comp : D.supplies (F.compre 0 1 (F.atom (.mem 0 0)).neg))
    (d : D.contradiction (Aux.target Q)) :
    ∃ n, ∀ w v x, D.pay n w → D.ok w v → M.ticket w x → D.win w := by
  obtain ⟨i,hi⟩ := d
  obtain ⟨j,hj⟩ := comp
  refine ⟨i+j+68,?_⟩
  intro w v x pay ok tk
  by_contra loss
  have l : M.Live true (i+j+68) w := ⟨pay,loss⟩
  have ov := M.sub ok (Env.read 0)
  obtain ⟨u,f,a,k,ti⟩ := l.force (p := induction (indexOf Q.index)) ov (by
    intro u f a k h
    apply hi u (f.act v) (M.lower (by omega) k.cost) (a.ok ok)
    simp only [Aux.target,List.mem_singleton]
    rintro _ rfl
    exact h)
  have vo := M.write (a.ok ok) (M.ext _ ) 0
  obtain ⟨_,g,c,r,y⟩ := k.force (p := F.ex .set 1 dual) vo (by
    intro t g c r h
    exact hj _ _ (M.lower (by omega) r.cost) (c.ok vo) h)
  obtain ⟨t,b,s,m,o,no,e⟩ := r.witness (c.ok vo) y
  have z : M.Dual t (put (b.act (g.act (put (f.act v) .set 0 M.outside))) .set 1 o) :=
    ⟨M.write (s.ok (c.ok vo)) no 1,by simp [put,Ren.act,c.stable rfl,s.stable rfl],e⟩
  exact z.applyInd (m.lower (by omega)) (s.ok (c.ok (a.ok ov)))
    (s.has (c.ok (a.ok ov)) (c.has (a.ok ov) ti)) (((a.trans c).trans s).keep rfl _ tk)

#print axioms target
end Numeric
end OmegaY.PTO.Gap.Comp
