import OneYTruth.BareGap.Updates
import OneYTruth.BareGap.Bound

/-! Create a later stage and check the entire guarded equation there. -/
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

open Aux.Joint Aux.Joint.Sparse

theorem again (T : Kit D r m) (i : Fin r) :
    T.data.supplies (Sparse.again i (T.sig.body i)) := by
  obtain ⟨n,test⟩ := T.convert i _ (T.sig.earlier i) (T.depth i) (T.sig.clean i)
  refine ⟨n+22,?_⟩
  intro w v pay ok t
  apply later (n:=n+21) pay
  intro u f e q x hx gt active
  by_contra loss
  have a : T.Loss (n+21) u := ⟨q,loss⟩
  have o := e.ready ok
  have b := o.write (s:=.ord) (z:=x) (name hx) 0
  obtain ⟨y,g,c,l,h⟩ := a.give (s:=.ord) (i:=0) (y:=x)
    (p:=(F.atom (.below 4 0)).both (updateAt i (T.sig.body i))) o
    (routeVal e ok t) (name hx)
  obtain ⟨z,k,s,j,h|h⟩ := l.both (c.ready b) h
  · have lt : (put (Store.map f v) .ord 0 x).ord 4 < (put (Store.map f v) .ord 0 x).ord 0 := by
      simpa [get,put,Store.map,ren,Ren.act] using gt _ ((show Ready w w.b v from ok) .ord 4).1
    rw [Store.compose] at h
    have low := (routeOrder (routeTrans c s) b 4 0).1.mpr lt
    apply j.loss
    apply unit (startFinite (j.lower (Nat.zero_le _)).pay 1)
    exact (Tag.bit_eq _ low) ▸ (show T.Holds z false (.bit _) from h)
  · have p := routeTrans c s
    rw [Store.compose] at h
    apply update test ⟨j.pay,j.loss⟩ (p.ready b) _ h
    have live := (p.armed (l:=i) hx trivial).mpr (active i)
    simpa [hereKey,keys,put,Store.map,ren,Ren.act] using live

end Kit

end OmegaY.PTO.Gap.Comp.Plane
