import OneYTruth.ACA.Syntax
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.EquivFin

/-! A diagram of names allows several names for the same element.
Passing to the quotient turns the diagram's equality into actual equality.
The transfer lemma permits arbitrary parameters and quantification. -/
namespace OneY.PairPTO.ACA

theorem countable_assignments : Countable (Σ p : Fml, Fin p.bound → Nat) :=
  inferInstance

namespace Fml

def Pre (E : Nat → Nat → Prop) (V : Nat → Nat → Nat → Prop)
    (P : Nat → Prop) (ρ : Nat → Nat) : Fml → Prop
  | .eq x y => E (ρ x) (ρ y)
  | .rel r x y => V r (ρ x) (ρ y)
  | .pred x => P (ρ x)
  | .neg p => ¬Pre E V P ρ p
  | .and p q => Pre E V P ρ p ∧ Pre E V P ρ q
  | .ex x p => ∃ a : Nat, Pre E V P (Function.update ρ x a) p

theorem pre_agree {E : Nat → Nat → Prop} {V : Nat → Nat → Nat → Prop}
    {P : Nat → Prop} {ρ σ : Nat → Nat} (p : Fml) (h : ∀ i, i < p.bound → ρ i = σ i) :
    Pre E V P ρ p ↔ Pre E V P σ p := by
  induction p generalizing ρ σ with
  | eq x y | rel _ x y =>
    rw [Pre, Pre, h x (by simp only [bound]; omega), h y (by simp only [bound]; omega)]
  | pred x => rw [Pre, Pre, h x (Nat.lt_succ_self x)]
  | neg p ih => exact not_congr (ih h)
  | and p q ih jh =>
    exact and_congr (ih fun i t => h i (t.trans_le (le_max_left _ _)))
      (jh fun i t => h i (t.trans_le (le_max_right _ _)))
  | ex x p ih =>
    rw [Pre, Pre]
    refine exists_congr fun a => ih fun i t => ?_
    by_cases e : i = x
    · subst i
      simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact h i (t.trans_le (le_max_right _ _))

end Fml

structure PreModel where
  E : Nat → Nat → Prop
  V : Nat → Nat → Nat → Prop
  P : Nat → Prop
  equiv : Equivalence E
  rel : ∀ r {x x' y y'}, E x x' → E y y' → (V r x y ↔ V r x' y')
  pred : ∀ {x y}, E x y → (P x ↔ P y)

namespace PreModel
variable (M : PreModel)

def eqv : Setoid Nat := ⟨M.E, M.equiv⟩

abbrev Dom : Type := Quotient M.eqv

def quo : Nat → M.Dom := Quotient.mk M.eqv

theorem quo_surjective : Function.Surjective M.quo := Quotient.mk_surjective

@[simp] theorem quo_eq (x y : Nat) : M.quo x = M.quo y ↔ M.E x y :=
  @Quotient.eq Nat M.eqv x y

def relQ (r : Nat) : M.Dom → M.Dom → Prop :=
  Quotient.lift₂ (M.V r) fun _ _ _ _ hx hy => propext (M.rel r hx hy)

def predQ : M.Dom → Prop :=
  Quotient.lift M.P fun _ _ h => propext (M.pred h)

@[simp] theorem relQ_quo (r i j : Nat) : M.relQ r (M.quo i) (M.quo j) ↔ M.V r i j :=
  Iff.rfl

@[simp] theorem predQ_quo (i : Nat) : M.predQ (M.quo i) ↔ M.P i := Iff.rfl

theorem lift_assignment (σ : Nat → M.Dom) : ∃ ρ : Nat → Nat, M.quo ∘ ρ = σ :=
  ⟨fun i => (M.quo_surjective (σ i)).choose,
    funext fun i => (M.quo_surjective (σ i)).choose_spec⟩

theorem transfer (ρ : Nat → Nat) (p : Fml) :
    Fml.Real M.relQ M.predQ (M.quo ∘ ρ) p ↔ Fml.Pre M.E M.V M.P ρ p := by
  induction p generalizing ρ with
  | eq x y => exact M.quo_eq _ _
  | rel _ _ _ | pred _ => exact Iff.rfl
  | neg p ih => exact not_congr (ih ρ)
  | and p q ih jh => exact and_congr (ih ρ) (jh ρ)
  | ex x p ih =>
    rw [Fml.Real, Fml.Pre]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨y, rfl⟩ := M.quo_surjective a
      rw [← Function.comp_update] at ha
      exact ⟨y, (ih _).mp ha⟩
    · rintro ⟨y, hy⟩
      refine ⟨M.quo y, ?_⟩
      rw [← Function.comp_update]
      exact (ih _).mpr hy

theorem transfer_update (ρ : Nat → Nat) (x y : Nat) (p : Fml) :
    Fml.Real M.relQ M.predQ (Function.update (M.quo ∘ ρ) x (M.quo y)) p ↔
      Fml.Pre M.E M.V M.P (Function.update ρ x y) p := by
  rw [← Function.comp_update]
  exact M.transfer _ _

theorem transfer_all (x : Nat) (p : Fml) :
    (∀ σ : Nat → M.Dom, ∀ a : M.Dom, Fml.Real M.relQ M.predQ (Function.update σ x a) p) ↔
    (∀ ρ : Nat → Nat, ∀ y : Nat, Fml.Pre M.E M.V M.P (Function.update ρ x y) p) := by
  constructor
  · exact fun h ρ y => (M.transfer_update ρ x y p).mp (h _ _)
  · intro h σ a
    obtain ⟨ρ, rfl⟩ := M.lift_assignment σ
    obtain ⟨y, rfl⟩ := M.quo_surjective a
    exact (M.transfer_update ρ x y p).mpr (h ρ y)

end PreModel
end OneY.PairPTO.ACA

#print axioms OneY.PairPTO.ACA.PreModel.transfer
#print axioms OneY.PairPTO.ACA.PreModel.transfer_all
