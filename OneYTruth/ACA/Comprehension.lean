import OneYTruth.ACA.Second
import OneYTruth.ACA.Separation

/-! Arithmetic comprehension with arbitrary number and set parameters.
The second-order part consists of all predicates definable with number
parameters from the distinguished predicate of the separating model. -/
namespace OneY.PairPTO.ACA.Second
open Formula Function
variable {N : Type} [Nonempty N] {W : Nat → N → N → Prop}
  {D : (N → Prop) → Prop} {P : N → Prop} {η : Nat → N → Prop}

def Formula.arith : Formula → Prop
  | .eq _ _ | .rel _ _ _ | .mem _ _ => True
  | .neg p | .ex _ p => p.arith
  | .and p q => p.arith ∧ q.arith
  | .exSet _ _ => False

def Formula.firstOrder : Formula → Prop
  | .eq _ _ | .rel _ _ _ => True
  | .neg p | .ex _ p => p.firstOrder
  | .and p q => p.firstOrder ∧ q.firstOrder
  | .exSet _ _ | .mem _ _ => False

theorem formula_template (p : Formula) (hp : p.arith)
    (u : ∀ i, Definable W P (η i)) :
    Template W P (fun σ => p.Real W D σ η) := by
  induction p with
  | eq x y => exact DefFn.id W P x y
  | rel r x y => exact Definable₂.rel W P r x y
  | mem x X => exact (u X).use x
  | neg p ih => exact (ih hp).neg
  | and p q ih jh => exact (ih hp.1).and (jh hp.2)
  | ex x p ih => exact (ih hp).ex x
  | exSet => exact hp.elim

omit [Nonempty N] in
theorem template_slice {p : (Nat → N) → Prop} (h : Template W P p)
    (ρ : Nat → N) (x : Nat) : Definable W P (fun a => p (update ρ x a)) := by
  obtain ⟨b,s,t⟩ := h
  let k := b+x+1
  obtain ⟨f,τ,hτ⟩ := t k (by unfold k; omega)
  let σ := fun i => if i < k then ρ i else τ i
  refine ⟨f,σ,x,fun a => ?_⟩
  have e : ∀ i, k ≤ i → update σ x a i = τ i := by
    intro i hi
    rw [update_of_ne (show i ≠ x by unfold k at hi; omega)]
    exact if_neg (not_lt_of_ge hi)
  refine (s _ _ ?_).trans (hτ _ e)
  intro i hi
  by_cases a : i = x
  · simp [a]
  rw [update_of_ne a, update_of_ne a]
  exact (if_pos (show i < k by unfold k; omega)).symm

def comprehension (x X : Nat) (p : Formula) : Formula :=
  .exSet X (.all x (.and (.imp (.mem x X) p) (.imp p (.mem x X))))

theorem comprehension_valid {p : Formula} {X : Nat} (x : Nat) (hp : p.arith)
    (hX : ¬p.free true X) : Valid W (Definable W P) (comprehension x X p) := by
  intro ρ η hη
  let A := fun a => p.Real W (Definable W P) (update ρ x a) η
  have adm : Definable W P A := template_slice (formula_template p hp hη) ρ x
  refine ⟨A,adm,?_⟩
  rw [real_all]
  intro a
  simp only [Real, real_imp, update_self, real_updateSet hX]
  exact ⟨fun h => h,fun h => h⟩

/-- No set parameter appears in a pure number axiom. -/
def Formula.forget : Formula → Fml
  | .eq i j => .eq i j
  | .rel r i j => .rel r i j
  | .neg p => .neg p.forget
  | .and p q => .and p.forget q.forget
  | .ex i p => .ex i p.forget
  | .mem _ _ | .exSet _ _ => .eq 0 0

theorem Formula.pure (p : Formula) (hp : p.firstOrder) : p.forget.Pure := by
  induction p with
  | eq | rel => trivial
  | neg _ ih | ex _ _ ih => exact ih hp
  | and _ _ ih jh => exact ⟨ih hp.1,jh hp.2⟩
  | mem | exSet => exact hp.elim

omit [Nonempty N] in
theorem Formula.forget_real (p : Formula) (hp : p.firstOrder) (W : Nat → N → N → Prop)
    (D : (N → Prop) → Prop) (P : N → Prop) (ρ : Nat → N) (η : Nat → N → Prop) :
    p.Real W D ρ η ↔ p.forget.Real W P ρ := by
  induction p generalizing ρ with
  | eq | rel => rfl
  | neg _ ih => exact not_congr (ih hp _)
  | and _ _ ih jh => exact and_congr (ih hp.1 _) (jh hp.2 _)
  | ex _ _ ih => exact exists_congr fun _ => ih hp _
  | mem | exSet => exact hp.elim

def numberTruth (p : Formula) : Prop :=
  p.firstOrder ∧ ∀ ρ, p.forget.Real standard (fun _ => False) ρ

omit [Nonempty N] in
theorem number_valid (t : Transfer standard W P) {p : Formula} (hp : numberTruth p) :
    Valid W D p :=
  fun ρ η _ => (p.forget_real hp.1 W D P ρ η).mpr (t.truth _ (p.pure hp.1) hp.2 ρ)

def inductionOn (i : Nat) : Formula :=
  .allSet 0 (.imp
    (.all 0 (.imp (.all 1 (.imp (.rel i 1 0) (.mem 1 0))) (.mem 0 0)))
    (.all 0 (.mem 0 0)))

def wo (c : Nat.Partrec.Code) : Formula := inductionOn (indexOf c)

omit [Nonempty N] in
theorem real_inductionOn (ρ : Nat → N) (η : Nat → N → Prop) (i : Nat) :
    (inductionOn i).Real W D ρ η ↔ Induct D (W i) := by
  simp [inductionOn, Real, Induct]

omit [Nonempty N] in
theorem induction_valid {i : Nat} (h : Induct D (W i)) : Valid W D (inductionOn i) :=
  fun ρ η _ => (real_inductionOn ρ η i).mpr h

theorem valid_induction {i : Nat} (h : Valid W (Definable W P) (inductionOn i)) :
    Induct (Definable W P) (W i) := by
  let ρ := fun _ : Nat => Classical.arbitrary N
  exact (real_inductionOn ρ (fun _ => P) i).mp
    (h ρ _ fun _ => Definable.predicate _ _)

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.comprehension_valid
#print axioms OneY.PairPTO.ACA.Second.real_inductionOn
