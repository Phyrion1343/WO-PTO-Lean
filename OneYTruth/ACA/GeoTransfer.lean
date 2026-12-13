import OneYTruth.ACA.Define
import OneYTruth.ACA.Translate
import Mathlib.Computability.RE

/-!
# Transferring pure finite laws

All symbols are binary. We read a unary operation through its graph.
The same index is used in the standard and in the Henkin interpretation.
-/
namespace OneY.PairPTO.ACA

structure Transfer {N : Type} (V : Nat → Nat → Nat → Prop) (W : Nat → N → N → Prop)
    (P : N → Prop) : Prop where
  names : ∀ r : Nat → Nat → Prop,
    REPred (fun z : Nat × Nat => r z.1 z.2) → ∃ i, V i = r
  truth : ∀ f : Fml, f.Pure → (∀ ρ, f.Real V (fun _ => False) ρ) → ∀ τ, f.Real W P τ

namespace Transfer
open Fml

def arr (f g : Fml) := (f.and g.neg).neg
def iff' (f g : Fml) := (arr f g).and (arr g f)
def alt (f g : Fml) := (f.neg.and g.neg).neg
def all' (i : Nat) (f : Fml) := (Fml.ex i f.neg).neg

variable {N : Type} {W : Nat → N → N → Prop} {P : N → Prop} {V : Nat → Nat → Nat → Prop}
variable (h : Transfer V W P)

theorem real_arr (f g : Fml) (σ : Nat → N) :
    (arr f g).Real W P σ ↔ (f.Real W P σ → g.Real W P σ) := by
  simp [arr,Real]
theorem real_iff (f g : Fml) (σ : Nat → N) :
    (iff' f g).Real W P σ ↔ (f.Real W P σ ↔ g.Real W P σ) := by
  rw [iff',Real,real_arr,real_arr]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem real_alt (f g : Fml) (σ : Nat → N) :
    (alt f g).Real W P σ ↔ (f.Real W P σ ∨ g.Real W P σ) := by
  simp [alt,Real,or_iff_not_imp_left]
theorem real_all (i) (f : Fml) (σ : Nat → N) :
    (all' i f).Real W P σ ↔ ∀ a, f.Real W P (Function.update σ i a) := by
  simp [all',Real]

include h

theorem pr {r : Nat → Nat → Prop} (a : PrimrecRel r) : ∃ i, V i = r :=
  h.names _ (PrimrecPred.computablePred a).to_re

theorem name {f : Nat → Nat} (a : Primrec f) : ∃ i, V i = (fun x y => f x = y) :=
  h.pr (r := fun x y => f x = y) (Primrec.eq.comp (a.comp Primrec.fst) Primrec.snd)

variable [Nonempty N]

theorem function {i : Nat} {f : Nat → Nat} (a : V i = fun x y => f x = y) :
    ∃ g : N → N, W i = fun x y => g x = y := by
  have total := h.truth (all' 0 (.ex 1 (.rel i 0 1)))
    (by simp [all',Fml.Pure]) (by simp [real_all,Real,a]) (fun _ => Classical.arbitrary N)
  have single := h.truth (all' 0 (all' 1 (all' 2 (arr ((rel i 0 1).and (rel i 0 2)) (.eq 1 2)))))
    (by simp [all',arr,Fml.Pure]) (by simp [real_all,real_arr,Real,a]) (fun _ => Classical.arbitrary N)
  simp [real_all,real_arr,Real] at total single
  choose g e using total
  refine ⟨g,funext fun x => funext fun y => propext ⟨?_,?_⟩⟩
  · exact fun w => single x (g x) y (e x) w
  · exact fun w => w ▸ e x

theorem unary {f : Nat → Nat} (a : Primrec f) :
    ∃ i, ∃ g : N → N, (V i = fun x y => f x = y) ∧ (W i = fun x y => g x = y) ∧ DefFn W P g := by
  obtain ⟨i,e⟩ := h.name a
  obtain ⟨g,b⟩ := h.function e
  refine ⟨i,g,e,b,?_⟩
  have d := Definable₂.rel W P i
  rw [b] at d
  exact d

theorem order {i : Nat} (a : V i = (fun x y => x < y)) : IsStrictTotalOrder N (W i) := by
  have irr := h.truth (all' 0 (rel i 0 0).neg)
    (by simp [all',Fml.Pure]) (by simp [real_all,Real,a]) (fun _ => Classical.arbitrary N)
  have tri := h.truth (all' 0 (all' 1 (alt (rel i 0 1) (alt (.eq 0 1) (rel i 1 0)))))
    (by simp [all',alt,Fml.Pure]) (by
      simp only [real_all,real_alt,Real,a,Function.update_self,Function.update_of_ne,
        ne_eq,zero_ne_one,not_false_eq_true]
      exact fun _ => Nat.lt_trichotomy) (fun _ => Classical.arbitrary N)
  have tr := h.truth (all' 0 (all' 1 (all' 2 (arr ((rel i 0 1).and (rel i 1 2)) (rel i 0 2)))))
    (by simp [all',arr,Fml.Pure]) (by
      simp [real_all,real_arr,Real,a]
      exact fun _ _ _ => Nat.lt_trans) (fun _ => Classical.arbitrary N)
  simp [real_all,real_alt,real_arr,Real] at irr tri tr
  exact { irrefl := irr, trans := tr, trichotomous := fun x y l u =>
    ((tri x y).resolve_left l).resolve_right u }

end Transfer
end OneY.PairPTO.ACA
