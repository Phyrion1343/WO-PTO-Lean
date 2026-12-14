import OneYTruth.Gap.CompDual

namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}

variable {Q : Presentation} {M : Numeric D Q.lt} {v' : Vals R O}

theorem Dual.predecessor (a : M.Dual w v) (l : M.Live true 24 w)
    (ok : D.ok w v') (e : v'.real 0 = v.real 1)
    (p : D.has w true v' (premise (indexOf Q.index)))
    (y : ℕ) (lt : Q.lt y (v'.num 0)) (tk : M.ticket w y) : False := by
  have oy := M.write ok (M.num _ y) 1
  obtain ⟨_,_,z,j,b⟩ := l.univYes
    (p := arr (.atom (.test (indexOf Q.index) 1 0)) (mem 1)) ok p (M.num _ y)
  obtain ⟨_,_,c,k,h|h⟩ := j.arrYes (z.ok oy) b
  · refine k.loss (M.yes (.test _ _ _) ?_ (c.ok (z.ok oy)) (k.start 1).cost h)
    simpa [standard_order,Ren.act,put] using lt
  have m := z.trans c
  apply (a.move m).clash k _ h
  · simpa [put,Ren.act] using m.keep rfl _ tk
  simp [Ren.act,chain,put,e]

theorem Dual.descend (a : M.Dual w v) (l : M.Live true 47 w)
    (ok : D.ok w v') (e : v'.real 0 = v.real 1)
    (p : D.has w false v' (progress (indexOf Q.index))) : False := by
  obtain ⟨_,_,z,j,x,hx,b⟩ := l.univNo
    (p := arr (premise (indexOf Q.index)) (mem 0)) ok p
  have ox := M.write (z.ok ok) hx 0
  obtain ⟨_,_,c,k,t,h⟩ := j.arrNo ox b
  have m := z.trans c
  obtain ⟨_,_,s,d,tk⟩ := (a.move m).make k (by simp [Ren.act,chain,put,e]) h
  have ms := m.trans s
  apply d.loss
  apply M.ask (n := 24) tk d.cost
  intro y lt u f push eq pay ytk
  by_contra loss
  exact ((a.move ms).push push eq).predecessor ⟨pay,loss⟩
    (push.ok (s.ok (c.ok ox))) (by simp [Ren.act,chain,put,e])
    (push.has (s.ok (c.ok ox)) (s.has (c.ok ox) t)) y lt ytk

theorem Dual.applyInd (a : M.Dual w v) (l : M.Live true 62 w)
    (ok : D.ok w v') (p : D.has w true v' (induction (indexOf Q.index)))
    {x : ℕ} (tk : M.ticket w x) : False := by
  have name := M.read a.ok .set 1
  have ox := M.write ok name 0
  obtain ⟨_,_,z,j,b⟩ := l.univYes
    (p := arr (progress (indexOf Q.index)) total) ok p name
  obtain ⟨_,_,c,k,h|h⟩ := j.arrYes (z.ok ox) b
  · exact (a.move (z.trans c)).descend k (c.ok (z.ok ox))
      (congrArg (chain _ _).real (by simp [put,get])) h
  have m := z.trans c
  obtain ⟨_,_,s,d,t⟩ := k.univYes (p := mem 0) (m.ok ox) h (M.num _ x)
  have ms := m.trans s
  refine (a.move ms).clash (d.lower (by decide)) ?_ t ?_
  · simp [Ren.act,chain,put,get]
  simpa [Ren.act,put] using ms.keep rfl _ tk

end Numeric
end OmegaY.PTO.Gap.Comp
