import OneYTruth.ACA.Syntax
import OneYTruth.ACA.Structural

/-!
# Ground instances of named first-order formulas

The interpretation expands the arithmetic relations at a number valuation
and retains the free predicate as signed literals. Both the cut rank and
the depth of the proof of any true predicate-free instance are bounded
independently of the valuation.
-/
namespace OneY.PairPTO.ACA
open Ordinal
open scoped Classical

noncomputable def Form.truth (p : Prop) : Form :=
  .node (decide p) (fun _ => False) (fun _ => .lit true 0)

theorem Form.truth_der (R : Nat → Nat → Prop) {p : Prop} (hp : p) {h : Ordinal.{0}} :
    Der R 0 h {Form.truth p} := by
  rw [Form.truth, decide_eq_true hp]
  exact Der.conj (a := fun _ => 0) (Set.mem_singleton _)
    (fun _ h => h.elim) (fun _ h => h.elim)

theorem Form.not_truth_der (R : Nat → Nat → Prop) {p : Prop} (hp : ¬p) {h : Ordinal.{0}} :
    Der R 0 h {(Form.truth p).neg} := by
  rw [Form.truth, decide_eq_false hp, Form.neg]
  exact Der.conj (a := fun _ => 0) (Set.mem_singleton _)
    (fun _ h => h.elim) (fun _ h => h.elim)

namespace Fml

def size : Fml → Nat
  | .eq _ _ | .rel _ _ _ | .pred _ => 1
  | .neg p => size p
  | .and p q => max (size p) (size q) + 1
  | .ex _ p => size p + 1

def Pure : Fml → Prop
  | .eq _ _ | .rel _ _ _ => True
  | .pred _ => False
  | .neg p => Pure p
  | .and p q => Pure p ∧ Pure q
  | .ex _ p => Pure p

noncomputable def expand (V : Nat → Nat → Nat → Prop) (ρ : Nat → Nat) : Fml → Form
  | .eq x y => Form.truth (ρ x = ρ y)
  | .rel r x y => Form.truth (V r (ρ x) (ρ y))
  | .pred x => .lit true (ρ x)
  | .neg p => (expand V ρ p).neg
  | .and p q => .node true (fun i => i ≤ 1) (fun i =>
      if i = 0 then expand V ρ p else expand V ρ q)
  | .ex x p => .node false (fun _ => True) (fun a =>
      expand V (Function.update ρ x a) p)

theorem small (p : Fml) (V : Nat → Nat → Nat → Prop) (ρ : Nat → Nat) :
    Small p.size (p.expand V ρ) := by
  induction p generalizing ρ with
  | eq _ _ | rel _ _ _ => exact .node fun _ h => h.elim
  | pred _ => exact .lit
  | neg _ ih => exact (ih ρ).neg
  | and p q ih jh =>
    refine .node fun i _ => ?_
    by_cases e : i = 0
    · simp only [if_pos e]
      exact (ih ρ).mono (le_max_left _ _)
    · simp only [if_neg e]
      exact (jh ρ).mono (le_max_right _ _)
  | ex _ _ ih => exact .node fun _ _ => ih _

theorem expand_agree (p : Fml) (V : Nat → Nat → Nat → Prop) {ρ σ : Nat → Nat}
    (h : ∀ i, i < p.bound → ρ i = σ i) : p.expand V ρ = p.expand V σ := by
  induction p generalizing ρ σ with
  | eq x y | rel _ x y =>
    rw [expand, expand, h x (by simp only [bound]; omega), h y (by simp only [bound]; omega)]
  | pred x => rw [expand, expand, h x (Nat.lt_succ_self _)]
  | neg p ih => exact congrArg Form.neg (ih h)
  | and p q ih jh =>
    rw [expand, expand, ih (σ := σ) (fun i l => h i (l.trans_le (le_max_left _ _))),
      jh (σ := σ) (fun i l => h i (l.trans_le (le_max_right _ _)))]
  | ex x p ih =>
    rw [expand,expand]
    apply congrArg (Form.node false (fun _ => True))
    funext a
    refine ih fun i t => ?_
    by_cases e : i = x
    · subst i
      simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact h i (t.trans_le (le_max_right _ _))

theorem expand_rename (p : Fml) (V : Nat → Nat → Nat → Prop) (ρ : Nat → Nat)
    {f : Nat → Nat} (hf : Function.Injective f) :
    (p.rename f).expand V ρ = p.expand V (ρ ∘ f) := by
  induction p generalizing ρ with
  | eq _ _ | rel _ _ _ | pred _ => rfl
  | neg p ih => exact congrArg Form.neg (ih ρ)
  | and p q ih jh => rw [rename,expand,expand,ih,jh]
  | ex x p ih =>
    rw [rename,expand,expand]
    apply congrArg (Form.node false (fun _ => True))
    funext a
    rw [ih, Function.update_comp_eq_of_injective ρ hf x a]

variable {V : Nat → Nat → Nat → Prop} {P : Nat → Prop} {ρ : Nat → Nat}

private theorem one_mem {A : Form} {Γ : Set Form} :
    ({A} : Set Form) ⊆ insert A Γ :=
  Set.singleton_subset_iff.mpr (Set.mem_insert _ _)

private theorem less {a b : Nat} (h : a ≤ b) :
    (a : Ordinal.{0}) < ((b+1 : Nat) : Ordinal.{0}) :=
  Nat.cast_lt.mpr (Nat.lt_succ_of_le h)

theorem derive_pure (p : Fml) (R : Nat → Nat → Prop) (pure : p.Pure) :
    (p.Real V P ρ → Der R 0 (p.size : Ordinal.{0}) {p.expand V ρ}) ∧
    (¬ p.Real V P ρ → Der R 0 (p.size : Ordinal.{0}) {(p.expand V ρ).neg}) := by
  induction p generalizing ρ with
  | eq _ _ | rel _ _ _ =>
    exact ⟨fun h => Form.truth_der R h, fun h => Form.not_truth_der R h⟩
  | pred _ => exact False.elim pure
  | neg p ih =>
    refine ⟨(ih pure).2,fun h => ?_⟩
    rw [expand,Form.neg_neg]
    exact (ih pure).1 (not_not.mp h)
  | and p q ih jh =>
    have ip := ih (ρ := ρ) pure.1
    have iq := jh (ρ := ρ) pure.2
    let b := max p.size q.size
    let F : Nat → Form := fun i => if i = 0 then p.expand V ρ else q.expand V ρ
    constructor
    · intro h
      refine Der.conj (f := F) (d := fun i => i ≤ 1) (Set.mem_singleton _)
        (fun _ _ => less (le_refl b)) ?_
      intro i _
      by_cases e : i = 0
      · rw [show F i = p.expand V ρ from if_pos e]
        exact ((ip.1 h.1).raise (Nat.cast_le.mpr (le_max_left _ _))).weaken one_mem
      · rw [show F i = q.expand V ρ from if_neg e]
        exact ((iq.1 h.2).raise (Nat.cast_le.mpr (le_max_right _ _))).weaken one_mem
    · intro h
      by_cases a : p.Real V P ρ
      · have nq : ¬q.Real V P ρ := fun t => h ⟨a,t⟩
        exact Der.disj (f := fun i => (F i).neg) (d := fun i => i ≤ 1)
          (Set.mem_singleton _) (show 1 ≤ 1 by decide) (less (le_max_right p.size q.size))
          ((iq.2 nq).weaken one_mem)
      · exact Der.disj (f := fun i => (F i).neg) (d := fun i => i ≤ 1)
          (Set.mem_singleton _) (show 0 ≤ 1 by decide) (less (le_max_left p.size q.size))
          ((ip.2 a).weaken one_mem)
  | ex x p ih =>
    let F : Nat → Form := fun a => p.expand V (Function.update ρ x a)
    constructor
    · rintro ⟨a,h⟩
      exact Der.disj (i := a) (d := fun _ => True) (f := F)
        (Set.mem_singleton _) trivial (less (le_refl p.size)) (((ih pure).1 h).weaken one_mem)
    · intro h
      refine Der.conj (d := fun _ => True) (f := fun i => (F i).neg)
        (Set.mem_singleton _) (fun _ _ => less (le_refl p.size)) ?_
      intro a _
      exact ((ih (ρ := Function.update ρ x a) pure).2 (fun t => h ⟨a,t⟩)).weaken one_mem

theorem true_der (p : Fml) (R : Nat → Nat → Prop) (pure : p.Pure) (h : p.Real V P ρ) :
    Der R 0 (p.size : Ordinal.{0}) {p.expand V ρ} :=
  (p.derive_pure R pure).1 h

theorem false_der (p : Fml) (R : Nat → Nat → Prop) (pure : p.Pure) (h : ¬p.Real V P ρ) :
    Der R 0 (p.size : Ordinal.{0}) {(p.expand V ρ).neg} :=
  (p.derive_pure R pure).2 h

end Fml
end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.Fml.true_der
#print axioms OneY.PairPTO.ACA.Fml.false_der

