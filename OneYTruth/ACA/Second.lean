import OneYTruth.PairPTO.Finitary
import Mathlib.Logic.Function.Basic

/-! A Hilbert calculus for two-sorted arithmetic with number equality.
Arithmetic symbols are binary relations. The logical rules are independent
of the arithmetic axioms and the collection of sets in the model. -/
namespace OneY.PairPTO.ACA.Second
open Function Calibration

inductive Formula : Type
  | eq (x y : Nat)
  | rel (r x y : Nat)
  | mem (x X : Nat)
  | neg (p : Formula)
  | and (p q : Formula)
  | ex (x : Nat) (p : Formula)
  | exSet (X : Nat) (p : Formula)
  deriving DecidableEq

namespace Formula

def Real {N : Type} (W : Nat → N → N → Prop) (D : (N → Prop) → Prop)
    (ρ : Nat → N) (η : Nat → N → Prop) : Formula → Prop
  | .eq x y => ρ x = ρ y
  | .rel r x y => W r (ρ x) (ρ y)
  | .mem x X => η X (ρ x)
  | .neg p => ¬Real W D ρ η p
  | .and p q => Real W D ρ η p ∧ Real W D ρ η q
  | .ex x p => ∃ a : N, Real W D (update ρ x a) η p
  | .exSet X p => ∃ A : N → Prop, D A ∧ Real W D ρ (update η X A) p

def imp (p q : Formula) : Formula := .neg (.and p (.neg q))
def all (x : Nat) (p : Formula) : Formula := .neg (.ex x (.neg p))
def allSet (X : Nat) (p : Formula) : Formula := .neg (.exSet X (.neg p))

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
    {ρ : Nat → N} {η : Nat → N → Prop}

@[simp] theorem real_imp (p q : Formula) :
    (p.imp q).Real W D ρ η ↔ (p.Real W D ρ η → q.Real W D ρ η) := by
  simp [imp, Real, not_and]

@[simp] theorem real_all (x : Nat) (p : Formula) :
    (all x p).Real W D ρ η ↔ ∀ a, p.Real W D (update ρ x a) η := by
  simp [all, Real]

@[simp] theorem real_allSet (X : Nat) (p : Formula) :
    (allSet X p).Real W D ρ η ↔ ∀ A, D A → p.Real W D ρ (update η X A) := by
  simp [allSet, Real, not_and]

/-- Free variables of either sort. The Boolean tag is true for set variables. -/
def free (s : Bool) (i : Nat) : Formula → Prop
  | .eq x y | .rel _ x y => s = false ∧ (i = x ∨ i = y)
  | .mem x X => if s then i = X else i = x
  | .neg p => free s i p
  | .and p q => free s i p ∨ free s i q
  | .ex x p => (s = false → i ≠ x) ∧ free s i p
  | .exSet X p => (s = true → i ≠ X) ∧ free s i p

/-- Simultaneous capture-free replacement of number and set variables.
Each binder may choose a new name. The freshness test only examines
free variables in the finite body. -/
inductive Ren : (Nat → Nat) → (Nat → Nat) → Formula → Formula → Prop where
  | eq {f g x y} : Ren f g (.eq x y) (.eq (f x) (f y))
  | rel {f g r x y} : Ren f g (.rel r x y) (.rel r (f x) (f y))
  | mem {f g x X} : Ren f g (.mem x X) (.mem (f x) (g X))
  | neg {f g p p'} : Ren f g p p' → Ren f g (.neg p) (.neg p')
  | and {f g p p' q q'} : Ren f g p p' → Ren f g q q' → Ren f g (.and p q) (.and p' q')
  | ex {f g : Nat → Nat} {p p' : Formula} {x y : Nat}
      (fresh : ∀ i, p.free false i → i ≠ x → f i ≠ y)
      (inner : Ren (update f x y) g p p') : Ren f g (.ex x p) (.ex y p')
  | exSet {f g : Nat → Nat} {p p' : Formula} {X Y : Nat}
      (fresh : ∀ i, p.free true i → i ≠ X → g i ≠ Y)
      (inner : Ren f (update g X Y) p p') : Ren f g (.exSet X p) (.exSet Y p')

theorem Ren.identity (p : Formula) : Ren id id p p := by
  induction p with
  | eq => exact .eq
  | rel => exact .rel
  | mem => exact .mem
  | neg _ ih => exact .neg ih
  | and _ _ ih jh => exact .and ih jh
  | ex x p ih =>
    exact .ex (fun _ _ h => h) (by rw [show update (id : Nat → Nat) x x = id from update_eq_self x id]; exact ih)
  | exSet X p ih =>
    exact .exSet (fun _ _ h => h) (by rw [show update (id : Nat → Nat) X X = id from update_eq_self X id]; exact ih)

theorem Ren.transfer {p q : Formula} {f g : Nat → Nat} (r : Ren f g p q)
    {σ : Nat → N} {θ : Nat → N → Prop}
    (a : ∀ i, p.free false i → ρ i = σ (f i))
    (b : ∀ i, p.free true i → η i = θ (g i)) :
    p.Real W D ρ η ↔ q.Real W D σ θ := by
  induction r generalizing ρ η σ θ with
  | eq | rel =>
    rw [Real, Real, a _ ⟨rfl, Or.inl rfl⟩, a _ ⟨rfl, Or.inr rfl⟩]
  | mem => rw [Real, Real, a _ rfl, b _ rfl]
  | neg _ ih => exact not_congr (ih a b)
  | and _ _ ih jh =>
    exact and_congr (ih (fun i h => a i (.inl h)) (fun i h => b i (.inl h)))
      (jh (fun i h => a i (.inr h)) (fun i h => b i (.inr h)))
  | @ex f g p q x y fresh _ ih =>
    rw [Real, Real]
    refine exists_congr fun z => ih ?_ (fun i h => b i ⟨by simp, h⟩)
    intro i hi
    by_cases e : i = x
    · subst i; simp
    · rw [update_of_ne e, update_of_ne e, update_of_ne (fresh i hi e)]
      exact a i ⟨fun _ => e, hi⟩
  | @exSet f g p q X Y fresh _ ih =>
    rw [Real, Real]
    refine exists_congr fun Z => and_congr Iff.rfl (ih (fun i h => a i ⟨by simp, h⟩) ?_)
    intro i hi
    by_cases e : i = X
    · subst i; simp
    · rw [update_of_ne e, update_of_ne e, update_of_ne (fresh i hi e)]
      exact b i ⟨fun _ => e, hi⟩

/-- A propositional tautology test treats quantifiers as atoms. -/
def boolEval (v : Formula → Bool) : Formula → Bool
  | .neg p => !(boolEval v p)
  | .and p q => boolEval v p && boolEval v q
  | p => v p

theorem boolEval_real (p : Formula) :
    (letI := Classical.propDecidable
     p.boolEval (fun q => decide (q.Real W D ρ η)) = true) ↔ p.Real W D ρ η := by
  classical
  induction p with
  | neg p ih => simp only [boolEval, Bool.not_eq_true', Real, ← ih, Bool.not_eq_true]
  | and p q ih jh => simp only [boolEval, Bool.and_eq_true, ih, jh, Real]
  | _ => simp [boolEval]

end Formula

def Valid {N : Type} (W : Nat → N → N → Prop) (D : (N → Prop) → Prop)
    (φ : Formula) : Prop := ∀ (ρ : Nat → N) (η : Nat → N → Prop),
      (∀ i, D (η i)) → φ.Real W D ρ η

namespace Formula

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
    {ρ : Nat → N} {η : Nat → N → Prop}

theorem real_update {x : Nat} {p : Formula} (h : ¬p.free false x) (a : N) :
    p.Real W D (update ρ x a) η ↔ p.Real W D ρ η :=
  (Ren.identity p).transfer (fun i t => update_of_ne (show i ≠ x by rintro rfl; exact h t) _ _)
    (fun _ _ => rfl)

theorem real_updateSet {X : Nat} {p : Formula} (h : ¬p.free true X) (A : N → Prop) :
    p.Real W D ρ (update η X A) ↔ p.Real W D ρ η :=
  (Ren.identity p).transfer (fun _ _ => rfl)
    (fun i t => update_of_ne (show i ≠ X by rintro rfl; exact h t) _ _)

theorem Ren.num {x y : Nat} {p q : Formula} (r : Ren (update id x y) id p q) :
    p.Real W D (update ρ x (ρ y)) η ↔ q.Real W D ρ η := by
  refine r.transfer ?_ (fun _ _ => rfl)
  intro i _
  by_cases e : i = x
  · subst i; simp
  · simp [e]

theorem Ren.set {X Y : Nat} {p q : Formula} (r : Ren id (update id X Y) p q) :
    p.Real W D ρ (update η X (η Y)) ↔ q.Real W D ρ η := by
  refine r.transfer (fun _ _ => rfl) ?_
  intro i _
  by_cases e : i = X
  · subst i; simp
  · simp [e]

/-- Finite support of the propositional truth-table test. -/
def atoms : Formula → Finset Formula
  | .neg p => p.atoms
  | .and p q => p.atoms ∪ q.atoms
  | p => {p}

theorem eval_agree {v w : Formula → Bool} (p : Formula)
    (s : ∀ a ∈ p.atoms, v a = w a) : p.boolEval v = p.boolEval w := by
  induction p with
  | neg p ih => simp only [boolEval, ih s]
  | and p q ih jh =>
    rw [boolEval, boolEval,
      ih (fun _ m => s _ (Finset.mem_union_left _ m)),
      jh (fun _ m => s _ (Finset.mem_union_right _ m))]
  | _ => exact s _ (Finset.mem_singleton_self _)

def taut (p : Formula) : Prop :=
  ∀ v : ↥p.atoms → Bool, p.boolEval (fun a => if h : a ∈ p.atoms then v ⟨a, h⟩ else false) = true

theorem taut_iff (p : Formula) : p.taut ↔ ∀ v, p.boolEval v = true := by
  constructor
  · intro h v
    have e := h (fun a => v a.val)
    refine Eq.trans ?_ e
    apply p.eval_agree
    intro i hi
    rw [dif_pos hi]
  · intro h _
    exact h _

end Formula

open Formula

/-- The logical axiom schemes involve only propositional evaluation,
number equality and capture-free substitution of a single variable. -/
inductive Logical : Formula → Prop where
  | taut {p : Formula} : p.taut → Logical p
  | refl (x : Nat) : Logical (.eq x x)
  | replace {x y : Nat} {p q : Formula} : Ren (update id x y) id p q →
      Logical (.imp (.eq x y) (.imp p q))
  | introNum {x y : Nat} {p q : Formula} : Ren (update id x y) id p q →
      Logical (.imp q (.ex x p))
  | introSet {X Y : Nat} {p q : Formula} : Ren id (update id X Y) p q →
      Logical (.imp q (.exSet X p))
  | spec {x y : Nat} {p q : Formula} : Ren (update id x y) id p q →
      Logical (.imp (.all x p) q)
  | specSet {X Y : Nat} {p q : Formula} : Ren id (update id X Y) p q →
      Logical (.imp (.allSet X p) q)

/-- Extra hypotheses are universally closed, as are the base axioms.
Both existential elimination rules have the usual eigenvariable condition. -/
inductive Rule : ∀ n : Nat, (Fin n → Formula) → Formula → Prop where
  | logical {s : Fin 0 → Formula} {p} : Logical p → Rule 0 s p
  | mp {s : Fin 2 → Formula} {q} : s 1 = .imp (s 0) q → Rule 2 s q
  | gen {s : Fin 1 → Formula} (x : Nat) : Rule 1 s (.all x (s 0))
  | genSet {s : Fin 1 → Formula} (X : Nat) : Rule 1 s (.allSet X (s 0))
  | elim {s : Fin 1 → Formula} {p q : Formula} {x : Nat} : s 0 = .imp p q →
      ¬q.free false x → Rule 1 s (.imp (.ex x p) q)
  | elimSet {s : Fin 1 → Formula} {p q : Formula} {X : Nat} : s 0 = .imp p q →
      ¬q.free true X → Rule 1 s (.imp (.exSet X p) q)

def calculus (base : Set Formula) (wo : Nat.Partrec.Code → Formula) : Calculus Formula :=
  ⟨base, Rule, wo⟩

variable {N : Type} {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}

theorem Logical.valid {p : Formula} (d : Logical p) : Valid W D p := by
  intro ρ η hη
  cases d with
  | taut h => exact (boolEval_real _).mp ((taut_iff _).mp h _)
  | refl => rfl
  | @replace x y p q h =>
    rw [real_imp, real_imp, Real]
    intro e hp
    apply h.num.mp
    rwa [← e, update_eq_self]
  | introNum h =>
    rw [real_imp, Real]
    exact fun a => ⟨_, h.num.mpr a⟩
  | introSet h =>
    rw [real_imp, Real]
    exact fun a => ⟨_, hη _, h.set.mpr a⟩
  | spec h =>
    rw [real_imp, real_all]
    exact fun a => h.num.mp (a _)
  | specSet h =>
    rw [real_imp, real_allSet]
    exact fun a => h.set.mp (a _ (hη _))

theorem assignment {η : Nat → N → Prop} (h : ∀ i, D (η i)) (X : Nat)
    {A : N → Prop} (a : D A) : ∀ i, D (update η X A i) := by
  intro i
  by_cases e : i = X
  · subst i; rwa [update_self]
  · rw [update_of_ne e]
    exact h _

theorem Rule.valid {n : Nat} {s : Fin n → Formula} {p : Formula} (d : Rule n s p)
    (hs : ∀ i, Valid W D (s i)) : Valid W D p := by
  cases d with
  | logical h => exact h.valid
  | mp e =>
    intro ρ η hη
    have h := hs 1 ρ η hη
    rw [e, real_imp] at h
    exact h (hs 0 ρ η hη)
  | gen x =>
    intro ρ η hη
    rw [real_all]
    exact fun _ => hs 0 _ η hη
  | genSet X =>
    intro ρ η hη
    rw [real_allSet]
    exact fun _ a => hs 0 ρ _ (assignment hη X a)
  | @elim s p q x e fresh =>
    intro ρ η hη
    rw [real_imp, Real]
    rintro ⟨a, ha⟩
    have h := hs 0 (update ρ x a) η hη
    rw [e, real_imp, real_update fresh] at h
    exact h ha
  | @elimSet s p q X e fresh =>
    intro ρ η hη
    rw [real_imp, Real]
    rintro ⟨A, a, ha⟩
    have h := hs 0 ρ _ (assignment hη X a)
    rw [e, real_imp, real_updateSet fresh] at h
    exact h ha

theorem sound {base Γ : Set Formula} {wo : Nat.Partrec.Code → Formula} {φ : Formula}
    (d : Derives (calculus base wo) Γ φ)
    (b : ∀ p ∈ base, Valid W D p) (h : ∀ p ∈ Γ, Valid W D p) : Valid W D φ := by
  induction d with
  | base a => exact b _ a
  | hyp a => exact h _ a
  | rule r _ ih => exact Rule.valid r ih

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.sound
