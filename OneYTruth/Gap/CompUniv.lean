import OneYTruth.Gap.CompLogic

namespace OmegaY.PTO.Gap.Comp
open Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

namespace Numeric
variable {K r m : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
  (N : Numeric D P) {w : W} {v : Vals R O} {p q : F K r m} {n : ℕ}
variable {N} {b d : Bool} {s : Kind} {i : ℕ}

def rename (f : Ren R O) : (s : Kind) → Arg R O s → Arg R O s
  | .num => id
  | .set => f.real
  | .ord => f.ord

theorem moved (f : Ren R O) (v : Vals R O) (s : Kind) (i : ℕ) (x : Arg R O s) :
    f.act (put v s i x) = put (f.act v) s i (rename f s x) := by
  cases s <;> simp [Ren.act,put,rename,comp_update]

theorem Move.name {u : W} {f : Ren R O} (a : N.Move b w u f)
    (ok : D.ok w v) {z : Arg R O s} (z' : D.name w s z) :
    D.name u s (rename f s z) := by
  have h := N.read (a.ok (N.write ok z' 0)) s 0
  rwa [moved,get_put] at h

theorem Live.univYes (l : N.Live b (n+7) w) (ok : D.ok w v)
    (r : D.has w true v (univ s i p)) {x : Arg R O s} (z : D.name w s x) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧ D.has u true (f.act (put v s i x)) p := by
  obtain ⟨_,f,a,j,e⟩ := l.dbl (p := .all s i p.neg.neg) ok r
  obtain ⟨_,g,c,k,y⟩ := j.inst (a.ok ok) e (a.name ok z)
  rw [← moved] at y
  obtain ⟨_,_,t,h,d⟩ := k.dbl (c.ok (a.ok (N.write ok z i))) y
  exact ⟨_,_,(a.trans c).trans t,h,d⟩

theorem Live.univNo (l : N.Live b (n+7) w) (ok : D.ok w v)
    (r : D.has w false v (univ s i p)) :
    ∃ u f, N.Move b w u f ∧ N.Live b n u ∧
      ∃ x, D.name u s x ∧ D.has u false (put (f.act v) s i x) p := by
  obtain ⟨_,_,a,j,e⟩ := l.dbl (p := .all s i p.neg.neg) ok r
  obtain ⟨_,_,c,k,x,z,y⟩ := j.negAll (a.ok ok) e
  have h := c.ok (a.ok ok)
  obtain ⟨_,_,t,l,d⟩ := k.dbl (N.write h z i) y
  rw [moved] at d
  exact ⟨_,_,(a.trans c).trans t,l,_,t.name h z,d⟩

def mem (i : ℕ) : F K r m := .atom (.mem i 0)
def premise (t : ℕ) : F K r m := univ .num 1 (arr (.atom (.test t 1 0)) (mem 1))
def progress (t : ℕ) : F K r m := univ .num 0 (arr (premise t) (mem 0))
def total : F K r m := univ .num 0 (mem 0)
def induction (t : ℕ) : F K r m := univ .set 0 (arr (progress t) total)
theorem sameInd (t : ℕ) : (induction t : F K r m) = F.numbers (inductionOn t) := by rfl

end Numeric
end OmegaY.PTO.Gap.Comp
