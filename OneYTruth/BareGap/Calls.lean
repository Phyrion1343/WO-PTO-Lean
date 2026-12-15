import OneYTruth.BareGap.GuardTests

/-! Read and install recursive claims when the stage is armed. -/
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
theorem convert (T : Kit D r m) (i : Fin r) (p : F 0 r 3)
    (h : Continuations.earlierSymbols i p.shape) (bd : p.shape.depth ≤ D)
    (e : p.clean) : ∃ n, T.Tests i p n := by
  induction p with
  | atom a => exact ⟨_,atom_tests _ _ h⟩
  | imp p q a b =>
    simp only [F.shape,Prices.Form.depth] at bd
    obtain ⟨_,s⟩ := a h.1 (by omega) e.1
    obtain ⟨_,t⟩ := b h.2 (by omega) e.2
    exact ⟨_,s.imp t bd⟩
  | all s x p a =>
    obtain ⟨_,j⟩ := a h (Nat.le_of_succ_le bd) e.2
    exact ⟨_,j.all bd e.1⟩

def readArgs (v : Store 0 r 3 (Dot (r+1) m)) := v.arg (params 0 3)
def claim (i : Fin r) : F 0 r 3 := .atom (.call i (keys 0) (params 0 3))

omit [WellFoundedLT (Dot (r+1) m)] in
theorem body_agree (T : Kit D r m) (i : Fin r) (v : Store 0 r 3 (Dot (r+1) m)) :
    Agree (T.sig.body i) v (Input.opened (hereKey v) (readArgs v)) := by
  intro s x hx
  have z := T.sig.closed i s x hx
  cases s with
  | num | set =>
    change x < 3 at z
    simp [get,Input.opened,z,readArgs,Val.arg,params]
  | ord =>
    change x < 0+1+3 at z
    by_cases e : x < 0+1
    · have : x = 0 := by omega
      subst x
      rfl
    have l : x-(0+1) < 3 := by omega
    simp [get,Input.opened,show x ≠ 0 by omega,l,readArgs,Val.arg,params,Nat.add_sub_of_le (Nat.le_of_not_gt e)]

omit [WellFoundedLT (Dot (r+1) m)] in
theorem unfoldAt (mono : Monotone (hereKey v)) :
    label .outer v (claim i) = Tag.query i (hereKey v) (readArgs v) := by
  rw [claim,label,evalAtom,if_pos ⟨mono,trivial⟩]
  rfl

theorem Lose.mono (l : T.Lose w n) (h : T.At w true .outer v (claim i)) :
    Monotone (hereKey v) := by
  by_contra bad
  unfold At at h
  rw [claim,label,evalAtom,if_neg (fun e => bad e.1)] at h
  exact l.loss h.finish

theorem open_call (ok : Ready w w.b v) (mono : Monotone (hereKey v))
    (h : T.At w true .outer v (claim i))
    (a : T.At w false (localMode i v) v (T.sig.body i)) : T.Win w := by
  unfold At at h
  rw [unfoldAt mono] at h
  obtain ⟨u,f,e,back,c⟩ := h.take
  apply back.raise
  have l := private_lt (p:=T.sig.body i) (a:=hereKey v) (ok.key (keys 0)) ok (gate D true)
    (by have := T.depth i; simp [gate,span]; omega) i false
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  have b := transport e a l
  rw [← e.toEmbed.label md ok] at b
  exact c (Holds.cast b ((T.body_agree i (Store.map f v)).label _))

theorem pack_call (ok : Ready w w.b v) (mono : Monotone (hereKey v))
    (arm : Armed w i (hereKey v 0) w.b)
    (l : T.Lose w (n+1)) (h : T.At w false .outer v (claim i))
    (a : T.At w true (localMode i v) v (T.sig.body i)) : False := by
  apply l.loss
  apply create l.pay (Nat.le_succ _) true (label .outer v (claim i)) (by rw [label_level]; exact Nat.zero_le _)
    (fun _ _ _ b => physical (M:=.outer) b ok trivial _)
  · intro u f e
    rw [unfoldAt mono]
    exact ⟨trivial,fun _ => (e.armed (a:=hereKey v 0) (l:=i) (ok.key (keys 0) 0).1 trivial).mpr arm⟩
  · intro u f e _
    have s : T.Shift w u f := e
    rw [unfoldAt mono]
    intro y
    exact clash (s.insideAt ok mono a) (Holds.cast y ((T.body_agree i (Store.map f v)).symm.label _))
  intro u f e _ y
  have s : T.Shift w u f := e
  rw [← e.toEmbed.label (M:=.outer) trivial ok] at y
  exact Holds.send (s.out ok h) y

end Kit

end OmegaY.PTO.Gap.Comp.Plane
