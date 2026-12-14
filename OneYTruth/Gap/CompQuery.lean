import OneYTruth.Gap.CompGuardLogic

namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


theorem convert (T : Setup K r m D X) (i : Fin r) (p : F K r m)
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

def readArgs (v : Store K r m X) := v.arg (params K m)
def claim (i : Fin r) : F K r m := .atom (.call i (keys K) (params K m))

omit [WellFoundedLT X] in
theorem body_agree (T : Setup K r m D X) (i : Fin r) (v : Store K r m X) :
    Agree (T.sig.body i) v (Input.opened (hereKey v) (readArgs v)) := by
  intro s x hx
  have z := T.sig.closed i s x hx
  cases s with
  | num | set =>
    change x < m at z
    simp [get,Input.opened,z,readArgs,Val.arg,params]
  | ord =>
    change x < K+1+m at z
    by_cases e : x < K+1
    · simp [get,Input.opened,Nat.le_of_lt_succ e,hereKey,keys]
    have l : x-(K+1) < m := by omega
    simp [get,Input.opened,show ¬x ≤ K by omega,l,readArgs,Val.arg,params,Nat.add_sub_of_le (Nat.le_of_not_gt e)]

omit [WellFoundedLT X] in
theorem unfoldAt (mono : Monotone (hereKey v)) :
    label .outer v (claim (K:=K) (m:=m) i) = Tag.query i (hereKey v) (readArgs v) := by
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
  obtain ⟨u,f,e,back,c⟩ := h.consume
  apply back.raise
  have l := T.private_lt (p:=T.sig.body i) (t:=hereKey v)
    (ok.key (keys K)) ok (Nat.lt_succ_of_le (T.depth i)) le_rfl i false
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  have b := supply e ok md a l
  exact c (Holds.cast b ((T.body_agree i (Store.map f v)).label _))

theorem pack_call (ok : Ready w w.b v) (mono : Monotone (hereKey v))
    (l : T.Lose w (n+1)) (h : T.At w false .outer v (claim i))
    (a : T.At w true (localMode i v) v (T.sig.body i)) : False := by
  apply l.loss
  have hi : r+2 ≤ r+4 := by omega
  apply create (n:=n) (j:=r+4) l.pay hi true (label .outer v (claim i))
    (fun _ _ _ b => b.ready (M:=.outer) ok trivial _)
  · intro u f e _
    have s : T.Shift w u f := ⟨e.toEmbed,fun z => e.all z hi⟩
    rw [unfoldAt mono]
    intro y
    exact clash (.inr (T.depth i)) (s.insideAt ok mono a)
      (Holds.cast y ((T.body_agree i (Store.map f v)).symm.label _))
  intro u f e _ y
  have s : T.Shift w u f := ⟨e.toEmbed,fun z => e.all z hi⟩
  rw [← e.toEmbed.label (M:=.outer) trivial ok] at y
  exact clash (.inl rfl) y (s.out ok h)

#print axioms convert
#print axioms pack_call
#print axioms open_call
end OmegaY.PTO.Gap.Comp.Setup
