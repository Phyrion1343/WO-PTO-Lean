import OneYTruth.WeakTR.ShapeCodes

/-! An interpreted number program and its standard graph can be used together in first-order transfer. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
variable {N R O : Type} {B : Source.Structure N R O} {P : N → Prop}

structure Fn (B : Source.Structure N R O) (f : ℕ → ℕ) where
  index : ℕ
  app : N → N
  correct : standard index = fun x y => f x = y
  interp : B.test index = fun x y => app x = y

variable {f g : ℕ → ℕ}
noncomputable def build [Nonempty N] (h : ModelOf numberTruth B.test B.sets) (v : Primrec f) :
    Fn B f := by
  apply Classical.choice
  obtain ⟨i,u,e,k,_⟩ := (h.transfer (fun _ => False)).unary v
  exact ⟨⟨i,u,e,k⟩⟩

theorem Fn.defines [Nonempty N] [Nonempty R] [Nonempty O] (a : Fn B f) {X : Type} {Γ : OmegaY.PTO.Gap.Aux.Ctx N R O X}
    {p q : X → N} (b : OmegaY.PTO.Gap.SetTree.Term Γ.num p) (c : OmegaY.PTO.Gap.SetTree.Term Γ.num q) :
    Source.Defined B Γ (fun i => a.app (p i) = q i) := by
  have t := Source.Defined.test (B:=B) a.index b c
  exact t.congr (fun _ => by rw [a.interp])

open Transfer Fml
variable [Nonempty N] (h : ModelOf numberTruth B.test B.sets)
include h

theorem Fn.compare (a : Fn B f) (b : Fn B g) (l : ∀ x, f x = g x) :
    ∀ i, a.app i = b.app i := by
  have k := (h.transfer (fun _ => False)).truth
    (all' 0 (all' 1 (arr (.rel a.index 0 1) (.rel b.index 0 1))))
    (by simp [all',arr,Fml.Pure]) (by simp [real_all,real_arr,Real,a.correct,b.correct,l])
    (fun _ => Classical.arbitrary N)
  simp only [real_all,real_arr,Real,a.interp,b.interp,Function.update_self,
    Function.update_of_ne (show (0:ℕ) ≠ 1 by decide)] at k
  exact fun i => (k i _ rfl).symm

theorem Fn.link (a : Fn B f) (b : Fn B g) {i j : ℕ}
    (e : ∀ x y, standard i x y → standard j (f x) (g y)) :
    ∀ x y, B.test i x y → B.test j (a.app x) (b.app y) := by
  have k := (h.transfer (fun _ => False)).truth
    (all' 0 (all' 1 (all' 2 (all' 3 (arr (.rel i 0 1) (arr (.rel a.index 0 2)
      (arr (.rel b.index 1 3) (.rel j 2 3))))))))
    (by simp [all',arr,Fml.Pure]) (by simp [real_all,real_arr,Real,a.correct,b.correct]; exact e)
    (fun _ => Classical.arbitrary N)
  simp [real_all,real_arr,Real,a.interp,b.interp] at k
  exact k

end Internal
end Script

end OneY.WeakTR
