import OneYTruth.BareGap.AtomicTests

/-! Extend the guarded comparison from atoms to arbitrary clean formulas. -/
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
theorem Shift.here (e : T.Shift w u f) (ok : Ready w w.b v)
    (mono : Monotone (hereKey v)) : Monotone (hereKey (Store.map f v)) :=
  (e.ordered (ok.key (keys 0))).mpr mono

theorem Shift.out (e : T.Shift w u f) (ok : Ready w w.b v)
    (h : T.At w d .outer v p) : T.At u d .outer (Store.map f v) p :=
  e.at' (M:=.outer) trivial ok h

theorem Shift.insideAt (e : T.Shift w u f) (ok : Ready w w.b v)
    (mono : Monotone (hereKey v)) (h : T.At w d (localMode i v) v p) :
    T.At u d (localMode i (Store.map f v)) (Store.map f v) p :=
  e.at' (M:=localMode i v) ⟨ok.key _,mono⟩ ok h

omit [WellFoundedLT (Dot (r+1) m)] in
theorem Shift.power (e : T.Shift w u f) (ok : Ready w w.b v)
    (h : Armed w i (hereKey v 0) w.b) : Armed u i (hereKey (Store.map f v) 0) u.b :=
  (e.armed (l:=i) (a:=hereKey v 0) (ok.key (keys 0) 0).1 trivial).mpr h

theorem Tests.imp {k : ℕ} (a : T.Tests i p n) (b : T.Tests i q k)
    (_bd : (p.imp q).shape.depth ≤ D) : T.Tests i (p.imp q) (max n k + 3) := by
  intro w v d l ok mono arm x y
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  rw [F.guarded] at y
  cases d
  · obtain ⟨u,f,h,j,hp,hq⟩ := l.negImp ok md arm x
    have o := h.ready ok
    have m' := h.here ok mono
    obtain ⟨z,g,s,t,zp|zq⟩ := j.posImp (M:=.outer) o trivial trivial (h.out ok y)
    · exact a (d:=true) (t.lower (le_max_left _ _)) (s.ready o) (s.here o m') (s.power o (h.power ok arm))
        (s.insideAt o m' hp) zp
    exact b (d:=false) (t.lower (le_max_right _ _)) (s.ready o) (s.here o m') (s.power o (h.power ok arm))
      (s.insideAt o m' hq) zq
  obtain ⟨u,f,h,j,hp,hq⟩ := l.negImp (M:=.outer) ok trivial trivial y
  have o := h.ready ok
  have m' := h.here ok mono
  obtain ⟨z,g,s,t,zp|zq⟩ := j.posImp o (h.mode md) (h.power ok arm) (h.insideAt ok mono x)
  · exact a (d:=false) (t.lower (le_max_left _ _)) (s.ready o) (s.here o m') (s.power o (h.power ok arm)) zp (s.out o hp)
  exact b (d:=true) (t.lower (le_max_right _ _)) (s.ready o) (s.here o m') (s.power o (h.power ok arm)) zq (s.out o hq)

omit [WellFoundedLT (Dot (r+1) m)] in
theorem here_write {s : Kind} {x : ℕ} (e : s = .ord → 0 < x)
    (v : Store 0 r 3 (Dot (r+1) m)) (y : Arg (Real 0 r 3 (Dot (r+1) m)) (Dot (r+1) m) s) :
    hereKey (put v s x y) = hereKey v := by
  cases s with
  | ord =>
    funext i
    change update v.ord x y i.val = v.ord i.val
    exact update_of_ne (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) (e rfl)).ne _ _
  | _ => rfl

theorem Tests.all {s : Kind} {x : ℕ} (a : T.Tests i p n)
    (_bd : (F.all s x p).shape.depth ≤ D) (e : s = .ord → 0 < x) :
    T.Tests i (.all s x p) (n+2) := by
  intro w v d l ok mono arm h y
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  rw [F.guarded] at y
  cases d
  · obtain ⟨u,f,b,j,t,t',hp⟩ := l.negAll ok md arm h
    have o := b.ready ok
    obtain ⟨z,g,c,k,py⟩ := j.posAll (M:=.outer) o trivial trivial (b.out ok y) t'
    have mon : Monotone (hereKey (put (Store.map f v) s x t)) :=
      (here_write e (Store.map f v) t).symm ▸ b.here ok mono
    have m' : (localMode i (put (Store.map f v) s x t)) = (localMode i v).map f :=
      congrArg (Mode.localAt i) (here_write e (Store.map f v) t)
    rw [← m'] at hp
    exact a (d:=false) k (c.ready (o.write t' x)) (c.here (o.write t' x) mon)
      (c.power (o.write t' x) (by rw [here_write e]; exact b.power ok arm)) (c.insideAt (o.write t' x) mon hp) py
  obtain ⟨u,f,b,j,t,t',hp⟩ := l.negAll (M:=.outer) ok trivial trivial y
  have o := b.ready ok
  obtain ⟨z,g,c,k,py⟩ := j.posAll o (b.mode md) (b.power ok arm) (b.insideAt ok mono h) t'
  have mon : Monotone (hereKey (put (Store.map f v) s x t)) :=
    (here_write e (Store.map f v) t).symm ▸ b.here ok mono
  refine a (d:=true) k (c.ready (o.write t' x)) (c.here (o.write t' x) mon)
    (c.power (o.write t' x) (by rw [here_write e]; exact b.power ok arm)) ?_
    (c.out (o.write t' x) hp)
  have m' : localMode i (Store.map g (put (Store.map f v) s x t)) =
      ((localMode i v).map f).map g :=
    congrArg (fun r => Mode.localAt i (g ∘ r)) (here_write e (Store.map f v) t)
  rwa [m']


end Kit

end OmegaY.PTO.Gap.Comp.Plane
