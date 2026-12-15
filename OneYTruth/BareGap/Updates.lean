import OneYTruth.BareGap.Calls
import OneYTruth.BareGap.Partial

/-! Verify both directions of the equation at any occupied stage. -/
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
def publicBody (i : Fin r) (p : F 0 r 3) :=
  (F.atom (.legal (keys 0))).both (p.guarded i (keys 0))

theorem wrap (test : T.Tests i (T.sig.body i) n)
    (l : T.Lose w (n+6)) (ok : Ready w w.b v) (arm : Armed w i (hereKey v 0) w.b)
    (h : T.At w true .outer v (publicBody i (T.sig.body i)))
    (c : T.At w false .outer v (claim i)) : False := by
  obtain ⟨u,f,a,j,hk,hp⟩ := l.posPair ok h
  have o := a.ready ok
  have mono : Monotone (hereKey (Store.map f v)) := Claim.pos.mp (j.legal hk)
  have md : (localMode i (Store.map f v)).present u u.b := ⟨o.key _,mono⟩
  obtain ⟨z,g,b,k,x|x⟩ := j.step o md (a.power ok arm) false (T.sig.body i) trivial (T.depth i)
  · exact test (d:=false) (k.lower (Nat.le_succ _)) (b.ready o) (b.here o mono)
      (b.power o (a.power ok arm)) x (b.out o hp)
  exact pack_call (b.ready o) (b.here o mono) (b.power o (a.power ok arm)) k (b.out o (a.out ok c)) x

theorem unwrap (test : T.Tests i (T.sig.body i) n)
    (l : T.Lose w (n+6)) (ok : Ready w w.b v) (arm : Armed w i (hereKey v 0) w.b)
    (c : T.At w true .outer v (claim i))
    (h : T.At w false .outer v (publicBody i (T.sig.body i))) : False := by
  obtain ⟨u,f,a,j,hk|hp⟩ := l.negPair ok h
  · exact Claim.neg.mp (j.legal hk) (j.mono (a.out ok c))
  have o := a.ready ok
  have mono := j.mono (a.out ok c)
  have md : (localMode i (Store.map f v)).present u u.b := ⟨o.key _,mono⟩
  obtain ⟨z,g,b,k,x|x⟩ := j.step o md (a.power ok arm) false (T.sig.body i) trivial (T.depth i)
  · exact k.loss (open_call (b.ready o) (b.here o mono) (b.out o (a.out ok c)) x)
  exact test (d:=true) k (b.ready o) (b.here o mono) (b.power o (a.power ok arm)) x (b.out o hp)


open Aux.Joint.Sparse

theorem update (test : T.Tests i (T.sig.body i) n)
    (l : T.Lose w (n+12)) (ok : Ready w w.b v) (arm : Armed w i (hereKey v 0) w.b)
    (h : T.At w false .outer v (updateAt i (T.sig.body i))) : False := by
  let p := claim i
  let q := publicBody i (T.sig.body i)
  obtain ⟨_,_,a,j,h|h⟩ := l.negPair (p:=p.imp q) (q:=q.imp p) ok h
  · obtain ⟨_,_,b,k,x,y⟩ := j.negImp (M:=.outer) (a.ready ok) trivial trivial h
    exact unwrap test k (b.ready (a.ready ok)) (b.power (a.ready ok) (a.power ok arm)) x y
  obtain ⟨_,_,b,k,x,y⟩ := j.negImp (M:=.outer) (a.ready ok) trivial trivial h
  exact wrap test k (b.ready (a.ready ok)) (b.power (a.ready ok) (a.power ok arm)) x y

theorem supplied (T : Kit D r m) (i : Fin r) :
    T.data.supplies ((seed i).imp (updateAt i (T.sig.body i))) := by
  obtain ⟨n,test⟩ := T.convert i _ (T.sig.earlier i) (T.depth i) (T.sig.clean i)
  refine ⟨n+13,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : T.Lose w (n+13) := ⟨pay,loss⟩
  obtain ⟨u,f,a,j,b,t⟩ := l.negImp (M:=.outer) (p:=seed i) (q:=updateAt i (T.sig.body i))
    ok trivial trivial h
  apply update test j (a.ready ok) _ t
  unfold At at b
  rw [seed,label,evalAtom] at b
  split at b
  · exact b.2.2.1 rfl
  exact False.elim (j.loss b.finish)

end Kit

end OmegaY.PTO.Gap.Comp.Plane
