import OneYTruth.ACA.RawSyntax

/-! Fixing the arithmetic meaning of the pairing used by programs.
Addition and multiplication are ordinary primitive recursive programs
on a pair of arguments. Their recursion equations follow from the
program equations themselves. The extra sentence fixes the bijection
to exactly the arithmetic formula used by Nat.pair. -/
namespace OneY.PairPTO.ACA.Second
open Nat.Partrec (Code)
open Calibration Fml Transfer

namespace PA
def previous : Code := .comp .right .right
def add : Code := .prec .id (.comp .succ previous)
def mul : Code := .prec .zero (.comp add (.pair previous .left))

theorem add_pr : NoSearch add := ⟨⟨trivial,trivial⟩,trivial,trivial,trivial⟩
theorem mul_pr : NoSearch mul := ⟨trivial,add_pr,⟨trivial,trivial⟩,trivial⟩

variable {N : Type} {W : Nat → N → N → Prop} (R : Raw W)

structure Arithmetic (R : Raw W) where
  plus : N → N → N
  times : N → N → N
  add_eval : ∀ a b, R.run add (R.pair a b) (plus a b)
  mul_eval : ∀ a b, R.run mul (R.pair a b) (times a b)

noncomputable def numbers : Arithmetic R where
  plus a b := (R.total add add_pr (R.pair a b)).choose
  times a b := (R.total mul mul_pr (R.pair a b)).choose
  add_eval a b := (R.total add add_pr (R.pair a b)).choose_spec
  mul_eval a b := (R.total mul mul_pr (R.pair a b)).choose_spec

namespace Arithmetic
variable {R : Raw W} (B : Arithmetic R)

private theorem prev (a b c : N) :
    R.run previous (R.pair a (R.pair b c)) c := by
  rw [previous,R.comp_eq]
  exact ⟨_,(R.right_eq _ _).mpr (R.right_pair _ _).symm,
    (R.right_eq _ _).mpr (R.right_pair _ _).symm⟩

theorem add_zero (x : N) : B.plus x R.zero = x := by
  apply R.functional _ _ _ _ (B.add_eval _ _)
  rw [add,R.prec_zero,Code.id,R.pair_eq]
  exact ⟨_,_,(R.left_eq _ _).mpr rfl,(R.right_eq _ _).mpr rfl,(R.pair_unpair _).symm⟩

theorem add_step (x y : N) : B.plus x (R.S y) = R.S (B.plus x y) := by
  apply R.functional _ _ _ _ (B.add_eval _ _)
  rw [add,R.prec_succ]
  exact ⟨_,B.add_eval x y,(R.comp_eq _ _ _ _).mpr
    ⟨_,prev x y (B.plus x y),(R.succ_eq _ _).mpr rfl⟩⟩

theorem mul_zero (x : N) : B.times x R.zero = R.zero := by
  apply R.functional _ _ _ _ (B.mul_eval _ _)
  rw [mul,R.prec_zero,R.zero_eq]

theorem mul_step (x y : N) : B.times x (R.S y) = B.plus (B.times x y) x := by
  apply R.functional _ _ _ _ (B.mul_eval _ _)
  rw [mul,R.prec_succ]
  refine ⟨_,B.mul_eval x y,(R.comp_eq _ _ _ _).mpr ⟨_,?_,B.add_eval _ _⟩⟩
  exact (R.pair_eq _ _ _ _).mpr ⟨_,_,prev x y (B.times x y),
    (R.left_eq _ _).mpr (R.left_pair _ _).symm,rfl⟩

end Arithmetic

theorem standard_add (x y : Nat) : (numbers Raw.standardModel).plus x y = x + y := by
  induction y with
  | zero => exact (numbers Raw.standardModel).add_zero x
  | succ y ih =>
    change (numbers Raw.standardModel).plus x (Raw.standardModel.S y) = _
    rw [Arithmetic.add_step,ih]
    rfl

theorem standard_mul (x y : Nat) : (numbers Raw.standardModel).times x y = x * y := by
  induction y with
  | zero => exact (numbers Raw.standardModel).mul_zero x
  | succ y ih =>
    change (numbers Raw.standardModel).times x (Raw.standardModel.S y) = _
    rw [Arithmetic.mul_step,standard_add,ih,Nat.mul_succ]

open RawSyntax
def axiomPair : Fml :=
  all' 0 (all' 1 (.ex 2 ((pair 0 1 2).and
    ((arr (lt 0 1) (.ex 3 ((call mul 1 1 3).and (call add 3 0 2)))).and
      (arr (lt 0 1).neg (.ex 3 ((call mul 0 0 3).and
        (.ex 4 ((call add 3 0 4).and (call add 4 1 2))))))))))

theorem pure_pair : axiomPair.Pure := by
  simp [axiomPair,all',arr,lt,call,RawSyntax.pair,run,Fml.Pure]

private def chart : Core W where
  zero := R.zero
  S := R.S
  G := ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,R.pair_unpair,
    funext fun x => funext fun y => propext ((R.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((R.snd_graph x y).trans eq_comm)⟩
  lookup := R.lookup
  z := funext fun x => funext fun y => propext ((R.zero_graph x y).trans eq_comm)
  s := funext fun x => funext fun y => propext ((R.succ_graph x y).trans eq_comm)
  u := funext fun x => funext fun y => propext ((R.lookup_graph x y).trans eq_comm)
  single c x y z e f := R.functional c x y z ((R.graph _ _ _).mp e) ((R.graph _ _ _).mp f)
  total c e x := by
    obtain ⟨y,g⟩ := R.total c e x
    exact ⟨y,(R.graph c x y).mpr g⟩

def PairLaw (B : Arithmetic R) : Prop :=
  ∀ x y, (W lessIndex x y → B.plus (B.times y y) x = R.pair x y) ∧
    (¬ W lessIndex x y → B.plus (B.plus (B.times x x) x) y = R.pair x y)

theorem pair_real (B : Arithmetic R) (ρ : Nat → N) :
    axiomPair.Real W (fun _ => False) ρ ↔ PairLaw R B := by
  have a (x y z) : W (Raw.runIndex add) (R.pair x y) z ↔ B.plus x y = z := by
    rw [R.graph]
    exact ⟨R.functional _ _ _ _ (B.add_eval _ _),fun e => e ▸ B.add_eval _ _⟩
  have b (x y z) : W (Raw.runIndex mul) (R.pair x y) z ↔ B.times x y = z := by
    rw [R.graph]
    exact ⟨R.functional _ _ _ _ (B.mul_eval _ _),fun e => e ▸ B.mul_eval _ _⟩
  simp (disch := decide) only [axiomPair,lt,real_all,real_arr,Real,
    real_pair (chart R),real_call (chart R)]
  simp [show (chart R).G.pair = R.pair from rfl,a,b,PairLaw]

theorem standard_pair (ρ : Nat → Nat) : axiomPair.Real standard (fun _ => False) ρ := by
  apply (pair_real Raw.standardModel (numbers _) ρ).mpr
  rw [PairLaw,standard_less]
  intro x y
  simp only [standard_add,standard_mul,show Raw.standardModel.pair = Nat.pair from rfl]
  exact ⟨fun h => by rw [Nat.pair,if_pos h],fun h => by rw [Nat.pair,if_neg h]⟩

end PA

def paBase : Set Formula := rawBase ∪ {liftF PA.axiomPair}
instance pa_decidable : DecidablePred paBase := fun p =>
  inferInstanceAs (Decidable (rawBase p ∨ p = liftF PA.axiomPair))

theorem pa_extends : rawBase ⊆ paBase := Set.subset_union_left

theorem pa_correct : Correct paBase := by
  rintro p (h|h)
  · exact raw_correct p h
  · obtain rfl := Set.mem_singleton_iff.mp h
    obtain ⟨a,e⟩ := lift_pure _ PA.pure_pair
    exact ⟨a,by rw [e]; exact PA.standard_pair⟩

theorem ModelOf.pa {N : Type} [Nonempty N] {W : Nat → N → N → Prop}
    {D : (N → Prop) → Prop} (m : ModelOf paBase W D) :
    ∃ R : Raw W, IsStrictTotalOrder N (W lessIndex) ∧ (∀ x, ¬ W lessIndex x R.zero) ∧
      (∀ i j, ¬ W lessIndex j (R.S i) ↔ W lessIndex i j) ∧
      (∀ i, i = R.zero ∨ ∃ j, R.S j = i) ∧ PA.PairLaw R (PA.numbers R) := by
  have small : ModelOf rawBase W D := by
    refine ⟨m.existsSet,?_⟩
    intro p h
    apply m.base
    cases h with
    | number e => exact .number (pa_extends e)
    | induction => exact .induction
    | comp e f => exact .comp e f
  obtain ⟨R,order,z,s,pred⟩ := small.raw
  refine ⟨R,order,z,s,pred,?_⟩
  obtain ⟨X,hX⟩ := m.existsSet
  let ρ := fun _ : Nat => Classical.arbitrary N
  have clause := m.base _ (.number (p := liftF PA.axiomPair) (.inr rfl)) ρ
    (fun _ => X) (fun _ => hX)
  obtain ⟨a,e⟩ := lift_pure _ PA.pure_pair
  have t := (Formula.forget_real _ a W D (fun _ => False) ρ (fun _ => X)).mp clause
  rw [e] at t
  exact (PA.pair_real _ _ ρ).mp t

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.pa_correct
#print axioms OneY.PairPTO.ACA.Second.ModelOf.pa
