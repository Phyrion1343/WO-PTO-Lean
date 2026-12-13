import OneYTruth.ACA.Support
import OneYTruth.ACA.Progress
import Mathlib.Logic.Equiv.Basic

/-! The formula for a least counterexample. Swapping the tested variable
with a fresh name renames bound occurrences too, avoiding capture. -/
namespace OneY.PairPTO.ACA.Fml
open Function

def counter (r x : Nat) (p : Fml) (y : Nat) : Fml :=
  .ex x (.and (.neg p) (.neg (.ex y
    (.and (.rel r y x) (.neg (p.rename (Equiv.swap x y)))))))

private theorem swap_update {N : Type} (ρ : Nat → N) (x y : Nat) (a b : N)
    (i : Nat) (lt : i < y) :
    (update (update ρ x a) y b ∘ Equiv.swap x y) i = update ρ x b i := by
  by_cases e : i = x
  · subst i
    simp
  · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne e lt.ne, update_of_ne lt.ne,
      update_of_ne e, update_of_ne e]

theorem real_counter {N : Type} (V : Nat → N → N → Prop) (P : N → Prop) (ρ : Nat → N)
    (r x : Nat) (p : Fml) (y : Nat) (fresh : p.bound ≤ y) (ne : y ≠ x) :
    Real V P ρ (counter r x p y) ↔
      ∃ a : N, ¬Real V P (update ρ x a) p ∧ ∀ b, V r b a → Real V P (update ρ x b) p := by
  simp only [counter, Real, update_self, update_of_ne ne.symm]
  refine exists_congr fun a => and_congr Iff.rfl ?_
  rw [not_exists]
  refine forall_congr' fun b => ?_
  rw [real_rename p (Equiv.swap x y).injective,
    real_agree p (fun i hi => swap_update ρ x y a b i (hi.trans_le fresh))]
  simp [not_and]

theorem expand_counter (V : Nat → Nat → Nat → Prop) (ρ : Env) (r x : Nat) (p : Fml)
    (y : Nat) (fresh : p.bound ≤ y) (ne : y ≠ x) :
    (counter r x p y).expand V ρ =
      Form.counter (V r) (fun i => p.expand V (update ρ x i)) := by
  change Form.existsN (fun a => Form.con (p.expand V (update ρ x a)).neg
    (Form.existsN fun b => Form.con
      (.truth (V r (update (update ρ x a) y b y) (update (update ρ x a) y b x)))
      ((p.rename (Equiv.swap x y)).expand V (update (update ρ x a) y b)).neg).neg) = _
  unfold Form.counter
  apply congrArg Form.existsN
  funext a
  apply congrArg (Form.con _)
  apply congrArg Form.neg
  apply congrArg Form.existsN
  funext b
  rw [update_self, update_of_ne ne.symm, update_self,
    p.expand_rename V _ (Equiv.swap x y).injective,
    p.expand_agree V (fun i hi => swap_update ρ x y a b i (hi.trans_le fresh))]

end OneY.PairPTO.ACA.Fml

#print axioms OneY.PairPTO.ACA.Fml.real_counter
#print axioms OneY.PairPTO.ACA.Fml.expand_counter
