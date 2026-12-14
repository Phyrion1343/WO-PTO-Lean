import OneYTruth.Gap.CompUniv

namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}


theorem Live.indStep (x : ℕ) {w : W} {v : Vals R O}
    (l : N.Live false (30*(x+1)) w) (ok : D.ok w v)
    (p : D.has w true v (progress lessIndex))
    (h : D.has w false (put v .num 0 x) (mem 0)) : False := by
  induction x using Nat.strong_induction_on generalizing w v with
  | h x ih =>
    let vx := put v .num 0 x
    have ox : D.ok w vx := N.write ok (N.num _ x) 0
    have l' : N.Live false (30*x+30) w := by rw [Nat.mul_add, Nat.mul_one] at l; exact l
    obtain ⟨_,_,a,j,e⟩ := l'.univYes (p := arr (premise lessIndex) (mem 0))
      ok p (N.num _ x)
    obtain ⟨_,_,c,k,z|z⟩ := j.arrYes (a.ok ox) e
    · have ac := a.trans c
      obtain ⟨_,_,t,g,y,hy,b⟩ :=
        k.univNo (p := arr (.atom (.test lessIndex 1 0)) (mem 1)) (ac.ok ox) z
      have oy := N.write (t.ok (ac.ok ox)) hy 1
      obtain ⟨u,f,d,r,lt,no⟩ := g.arrNo oy b
      have yx : y < x := by
        by_contra bad
        apply r.loss
        refine N.no (.test lessIndex 1 0) ?_ (d.ok oy) lt
        simpa [standard_less,Ren.act,put,vx] using bad
      have move := (ac.trans t).trans d
      refine ih y yx (r.lower (Nat.le_trans (Nat.mul_le_mul_left 30 (show y+1 ≤ x from yx)) (Nat.le_succ _))) (move.ok ok) (move.has ok p) ?_
      apply N.member (i := 1) (j := 0) _ _ no
      · simp [Ren.act,put]
      · rfl
    exact k.loss (N.invoke (c.ok (a.ok ox)) ((a.trans c).has ox h) z)

include N in
theorem natInd : D.supplies (F.numbers (inductionOn lessIndex)) := by
  rw [← sameInd]
  refine ⟨21,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : N.Live true (0+7+7+7) w := ⟨pay,loss⟩
  obtain ⟨_,_,a,j,x,hx,e⟩ := l.univNo (p := arr (progress lessIndex) total) ok h
  have ox := N.write (a.ok ok) hx 0
  obtain ⟨_,_,c,k,p,z⟩ := j.arrNo ox e
  obtain ⟨_,_,t,g,y,_,no⟩ := k.univNo (p := mem 0) (c.ok ox) z
  exact (g.start _).indStep y (t.ok (c.ok ox)) (t.has (c.ok ox) p) no

#print axioms natInd
end Numeric
end OmegaY.PTO.Gap.Comp
