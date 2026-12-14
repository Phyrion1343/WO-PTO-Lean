import OneYTruth.Gap.CompPlain
import OneYTruth.Gap.CompFrame
import OneYTruth.Gap.CompLaw

namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OneY.PairPTO.ACA Numeric
variable {K r m D : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u : T.State} {v : Store K r m X}
  {d : Bool} {p q : F K r m} {N : Numeric T.data T.P}


variable (M : Numeric T.data T.P)
include M

theorem simple (q : Simple p) : T.data.supplies p := by
  refine ⟨expense p,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : M.Live true (0+expense p) w := ⟨by rw [Nat.zero_add]; exact pay,loss⟩
  obtain ⟨u,f,a,j,y⟩ := l.trace ok q.1 h
  obtain ⟨B,en,eo,el,_,b⟩ := compatible (T:=T) (w:=u) j.cost j.loss
  exact Claim.neg.mp (trace_real B (fun x d => b d _ x (a.ok ok)) y) (q.2 B en eo el _)

theorem posNot (L : T.LawOps) {i j : ℕ} (pay : T.data.pay 2 w)
    (ok : T.data.ok w v) (lt : v.ord i < v.ord j)
    (h : T.data.has w true v (F.atom (.below i j)).neg) : T.Win w := by
  apply L.alloc false (.atom (.below i j)) trivial pay ok
  · intro u f a pay z
    have ha := (routePush a).ok ok
    have hx := (routePush a).has ok h
    apply L.alloc false F.bot trivial pay ha
    · intro t g b pay q
      by_contra loss
      obtain ⟨_,_,_,_,_,p⟩ := compatible (T:=T) (w:=t) pay loss
      exact Claim.pos.mp (p _ _ .bot ((routePush b).ok ha) q)
    intro t g b pay q
    have z' : T.data.has u true (Store.map f v) (.atom (.below i j)) := z
    exact M.invoke ((routePush b).ok ha) ((routePush b).has ha hx)
      ⟨(routePush b).has ha z',q⟩
  intro u f a pay z
  by_contra loss
  obtain ⟨B,_,_,el,_,p⟩ := compatible (T:=T) (w:=u) (M.lower (by decide) pay) loss
  apply Claim.neg.mp (p _ _ _ ((routePush a).ok ok) z)
  rw [Frame.atom,el]
  exact (routeOrder a ok i j).1.mpr lt

theorem larger (L : T.LawOps) (i j : ℕ) (ne : i ≠ j) :
    T.data.supplies (F.ex .ord j (.atom (.below i j))) := by
  refine ⟨5,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : M.Live true 5 w := ⟨pay,loss⟩
  obtain ⟨s,ρ,a,k,y⟩ := l.notNeg ok h
  apply k.loss
  apply L.later (n := 3) k.cost
  intro u f b pay z hz lt
  have o := (routePush b).ok (a.ok ok)
  have name : T.data.name u .ord z := ⟨hz,u.below _ (World.ordinal hz).mem⟩
  have ov := M.write o name j
  have lt' : (put (Store.map f (ρ.act v)) .ord j z).ord i < (put (Store.map f (ρ.act v)) .ord j z).ord j := by
    simp [put,ne,Store.map,ren,Ren.act]
    exact lt _ ((show Ready s s.b _ from a.ok ok) .ord i).1
  apply L.alloc false (F.atom (.below i j)).neg trivial pay ov
  · intro t g c pay r
    exact posNot M L pay ((routePush c).ok ov) ((routeOrder c ov i j).1.mpr lt') r
  intro t g c pay r
  have ht := (routePush c).ok ov
  have nm := M.read ht .ord j
  rw [Store.write] at r
  exact M.invoke ((routePush c).ok o) ((routePush c).has o ((routePush b).has (a.ok ok) y))
    ⟨g z,by simpa [Store.map,get,Ren.act,put,ren] using nm,r⟩

theorem laws (L : T.LawOps) (h : Law p) : T.data.supplies p := by
  rcases law_split h with q|⟨i,j,ne,rfl⟩
  · exact simple M q
  exact larger M L i j ne

#print axioms laws
end OmegaY.PTO.Gap.Comp.Setup
