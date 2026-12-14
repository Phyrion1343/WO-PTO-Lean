import OneYTruth.Gap.CompQuery

/-! Public recursion equations. A single case split at the private
body gives the value or its continuation. The value is wrapped at the
price of the predicate. Opening a call uses a strictly cheaper body. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


def publicBody (i : Fin r) (p : F K r m) :=
  (F.atom (.legal (keys K))).both (p.guarded i (keys K))

theorem wrap (test : T.Tests i (T.sig.body i) n)
    (l : T.Lose w (n+6)) (ok : Ready w w.b v)
    (h : T.At w true .outer v (publicBody i (T.sig.body i)))
    (c : T.At w false .outer v (claim i)) : False := by
  obtain ⟨u,f,a,j,hk,hp⟩ := l.posPair ok h
  have o := a.ready ok
  have mono : Monotone (hereKey (Store.map f v)) := Claim.pos.mp (j.legal hk)
  have md : (localMode i (Store.map f v)).present u u.b := ⟨o.key _,mono⟩
  obtain ⟨z,g,b,k,x|x⟩ := j.step o md false (T.sig.body i) trivial
  · exact test (d:=false) (k.lower (Nat.le_succ _)) (b.ready o) (b.here o mono)
      x (b.out o hp)
  exact pack_call (b.ready o) (b.here o mono) k (b.out o (a.out ok c)) x

theorem unwrap (test : T.Tests i (T.sig.body i) n)
    (l : T.Lose w (n+6)) (ok : Ready w w.b v)
    (c : T.At w true .outer v (claim i))
    (h : T.At w false .outer v (publicBody i (T.sig.body i))) : False := by
  obtain ⟨u,f,a,j,hk|hp⟩ := l.negPair ok h
  · exact Claim.neg.mp (j.legal hk) (j.mono (a.out ok c))
  have o := a.ready ok
  have mono := j.mono (a.out ok c)
  have md : (localMode i (Store.map f v)).present u u.b := ⟨o.key _,mono⟩
  obtain ⟨z,g,b,k,x|x⟩ := j.step o md false (T.sig.body i) trivial
  · exact k.loss (open_call (b.ready o) (b.here o mono) (b.out o (a.out ok c)) x)
  exact test (d:=true) k (b.ready o) (b.here o mono) x (b.out o hp)

theorem recursion (T : Setup K r m D X) (i : Fin r) :
    T.data.supplies (F.recursion i (T.sig.body i)) := by
  obtain ⟨n,test⟩ := T.convert i _ (T.sig.earlier i) (T.depth i) (T.sig.clean i)
  let p := claim (m:=m) (K:=K) i
  let q := publicBody i (T.sig.body i)
  refine ⟨n+12,?_⟩
  intro w v pay ok z
  by_contra loss
  have l : T.Lose w (n+12) := ⟨pay,loss⟩
  obtain ⟨_,_,a,j,h|h⟩ := l.negPair (p:=p.imp q) (q:=q.imp p) ok z
  · obtain ⟨_,_,b,k,x,y⟩ := j.negImp (M:=.outer) (a.ready ok) trivial (.inl rfl) h
    exact unwrap test k (b.ready (a.ready ok)) x y
  obtain ⟨_,_,b,k,x,y⟩ := j.negImp (M:=.outer) (a.ready ok) trivial (.inl rfl) h
  exact wrap test k (b.ready (a.ready ok)) x y

#print axioms recursion
end OmegaY.PTO.Gap.Comp.Setup
