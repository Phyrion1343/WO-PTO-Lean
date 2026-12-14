import OneYTruth.Gap.CompGuardAtom

namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


theorem Shift.here (e : T.Shift w u f) (ok : Ready w w.b v)
    (mono : Monotone (hereKey v)) : Monotone (hereKey (Store.map f v)) :=
  (e.ordered (ok.key (keys K))).mpr mono

theorem Shift.out (e : T.Shift w u f) (ok : Ready w w.b v)
    (h : T.At w d .outer v p) : T.At u d .outer (Store.map f v) p :=
  e.at' (M:=.outer) trivial ok h

theorem Shift.insideAt (e : T.Shift w u f) (ok : Ready w w.b v)
    (mono : Monotone (hereKey v)) (h : T.At w d (localMode i v) v p) :
    T.At u d (localMode i (Store.map f v)) (Store.map f v) p :=
  e.at' (M:=localMode i v) ⟨ok.key _,mono⟩ ok h

theorem Tests.imp {k : ℕ} (a : T.Tests i p n) (b : T.Tests i q k)
    (bd : (p.imp q).shape.depth ≤ D) : T.Tests i (p.imp q) (max n k + 3) := by
  intro w v d l ok mono x y
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  rw [F.guarded] at y
  cases d
  · obtain ⟨u,f,h,j,hp,hq⟩ := l.negImp ok md (.inr bd) x
    have o := h.ready ok
    have m' := h.here ok mono
    obtain ⟨z,g,s,t,zp|zq⟩ := j.posImp (M:=.outer) o trivial (.inl rfl) (h.out ok y)
    · exact a (d:=true) (t.lower (le_max_left _ _)) (s.ready o) (s.here o m')
        (s.insideAt o m' hp) zp
    exact b (d:=false) (t.lower (le_max_right _ _)) (s.ready o) (s.here o m')
      (s.insideAt o m' hq) zq
  obtain ⟨u,f,h,j,hp,hq⟩ := l.negImp (M:=.outer) ok trivial (.inl rfl) y
  have o := h.ready ok
  have m' := h.here ok mono
  obtain ⟨z,g,s,t,zp|zq⟩ := j.posImp o (h.mode md) (.inr bd) (h.insideAt ok mono x)
  · exact a (d:=false) (t.lower (le_max_left _ _)) (s.ready o) (s.here o m') zp (s.out o hp)
  exact b (d:=true) (t.lower (le_max_right _ _)) (s.ready o) (s.here o m') zq (s.out o hq)

omit [LinearOrder X] [WellFoundedLT X] in
theorem here_write {s : Kind} {x : ℕ} (e : s = .ord → K < x)
    (v : Store K r m X) (y : Arg (Real K r m X) X s) :
    hereKey (put v s x y) = hereKey v := by
  cases s with
  | ord =>
    funext i
    change update v.ord x y i.val = v.ord i.val
    exact update_of_ne (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) (e rfl)).ne _ _
  | _ => rfl

theorem Tests.all {s : Kind} {x : ℕ} (a : T.Tests i p n)
    (bd : (F.all s x p).shape.depth ≤ D) (e : s = .ord → K < x) :
    T.Tests i (.all s x p) (n+2) := by
  intro w v d l ok mono h y
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  rw [F.guarded] at y
  cases d
  · obtain ⟨u,f,b,j,t,t',hp⟩ := l.negAll ok md (.inr bd) h
    have o := b.ready ok
    obtain ⟨z,g,c,k,py⟩ := j.posAll (M:=.outer) o trivial (.inl rfl) (b.out ok y) t'
    have mon : Monotone (hereKey (put (Store.map f v) s x t)) :=
      (here_write e (Store.map f v) t).symm ▸ b.here ok mono
    have m' : (localMode i (put (Store.map f v) s x t)) = (localMode i v).map f :=
      congrArg (Mode.localAt i) (here_write e (Store.map f v) t)
    rw [← m'] at hp
    exact a (d:=false) k (c.ready (o.write t' x)) (c.here (o.write t' x) mon)
      (c.insideAt (o.write t' x) mon hp) py
  obtain ⟨u,f,b,j,t,t',hp⟩ := l.negAll (M:=.outer) ok trivial (.inl rfl) y
  have o := b.ready ok
  obtain ⟨z,g,c,k,py⟩ := j.posAll o (b.mode md) (.inr bd) (b.insideAt ok mono h) t'
  have mon : Monotone (hereKey (put (Store.map f v) s x t)) :=
    (here_write e (Store.map f v) t).symm ▸ b.here ok mono
  refine a (d:=true) k (c.ready (o.write t' x)) (c.here (o.write t' x) mon) ?_
    (c.out (o.write t' x) hp)
  have m' : localMode i (Store.map g (put (Store.map f v) s x t)) =
      ((localMode i v).map f).map g :=
    congrArg (fun r => Mode.localAt i (g ∘ r)) (here_write e (Store.map f v) t)
  rwa [m']

end OmegaY.PTO.Gap.Comp.Setup
