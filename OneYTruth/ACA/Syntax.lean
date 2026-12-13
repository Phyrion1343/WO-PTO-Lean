import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.DeriveCountable

/-! First-order formulas with named number variables. A countable family
of binary relations supplies the arithmetic vocabulary. The single unary
predicate remains open for transfinite induction. -/
namespace OneY.PairPTO.ACA

inductive Fml : Type
  | eq (x y : Nat)
  | rel (r x y : Nat)
  | pred (x : Nat)
  | neg (p : Fml)
  | and (p q : Fml)
  | ex (x : Nat) (p : Fml)
  deriving Countable

namespace Fml

def Real {N : Type} (V : Nat → N → N → Prop) (P : N → Prop) (ρ : Nat → N) : Fml → Prop
  | .eq x y => ρ x = ρ y
  | .rel r x y => V r (ρ x) (ρ y)
  | .pred x => P (ρ x)
  | .neg p => ¬Real V P ρ p
  | .and p q => Real V P ρ p ∧ Real V P ρ q
  | .ex x p => ∃ a : N, Real V P (Function.update ρ x a) p

/-- Rename all number variables, including bound occurrences. -/
def rename (f : Nat → Nat) : Fml → Fml
  | .eq x y => .eq (f x) (f y)
  | .rel r x y => .rel r (f x) (f y)
  | .pred x => .pred (f x)
  | .neg p => .neg (rename f p)
  | .and p q => .and (rename f p) (rename f q)
  | .ex x p => .ex (f x) (rename f p)

/-- Strict upper bound on all number variables, including binders. -/
def bound : Fml → Nat
  | .eq x y | .rel _ x y => max (x+1) (y+1)
  | .pred x => x+1
  | .neg p => bound p
  | .and p q => max (bound p) (bound q)
  | .ex x p => max (x+1) (bound p)

variable {N : Type} {V : Nat → N → N → Prop} {P : N → Prop} {ρ σ : Nat → N}

theorem real_agree (p : Fml) (h : ∀ i, i < p.bound → ρ i = σ i) :
    Real V P ρ p ↔ Real V P σ p := by
  induction p generalizing ρ σ with
  | eq x y | rel _ x y =>
    rw [Real, Real, h x (by simp only [bound]; omega), h y (by simp only [bound]; omega)]
  | pred x => rw [Real, Real, h x (Nat.lt_succ_self x)]
  | neg p ih => exact not_congr (ih h)
  | and p q ih jh =>
    exact and_congr (ih fun i t => h i (t.trans_le (le_max_left _ _)))
      (jh fun i t => h i (t.trans_le (le_max_right _ _)))
  | ex x p ih =>
    rw [Real, Real]
    refine exists_congr fun a => ih fun i t => ?_
    by_cases e : i = x
    · subst i
      simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact h i (t.trans_le (le_max_right _ _))

theorem real_rename {f : Nat → Nat} (p : Fml) (hf : Function.Injective f) :
    Real V P ρ (p.rename f) ↔ Real V P (ρ ∘ f) p := by
  induction p generalizing ρ with
  | eq _ _ | rel _ _ _ | pred _ => rfl
  | neg p ih => exact not_congr ih
  | and p q ih jh => exact and_congr ih jh
  | ex x p ih =>
    rw [rename, Real, Real]
    refine exists_congr fun a => ?_
    rw [ih, Function.update_comp_eq_of_injective ρ hf x a]

end Fml
end OneY.PairPTO.ACA

#print axioms OneY.PairPTO.ACA.Fml.real_agree
#print axioms OneY.PairPTO.ACA.Fml.real_rename
