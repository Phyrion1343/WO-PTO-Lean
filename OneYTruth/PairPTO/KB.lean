import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Principal

/-!
Kleene–Brouwer orders on trees of runs coded by natural numbers.

Different codes are allowed to lead to the same child. The underlying relation
only has to be accessible at the chosen starting point. Paths read from left to
right, with the first code executed first.
-/

namespace OneY.PairPTO.KB

open Ordinal
open scoped Ordinal

variable {X : Type} {R : X → X → Prop} {x : X}

/-- A presentation of all possible one-step transitions by natural codes. -/
structure Branching (R : X → X → Prop) where
  next : X → Nat → X
  enabled : X → Nat → Prop
  steps : ∀ {a b}, R b a ↔ ∃ i, enabled a i ∧ next a i = b

/-- Strict Kleene–Brouwer order, with extensions preceding their prefixes. -/
def Before : List Nat → List Nat → Prop
  | [], _ => False
  | _ :: _, [] => True
  | i :: p, j :: q => i < j ∨ i = j ∧ Before p q

theorem Before.trichotomy (p q : List Nat) : Before p q ∨ p = q ∨ Before q p := by
  induction p generalizing q with
  | nil => cases q <;> simp [Before]
  | cons i p ih =>
    cases q with
    | nil => exact Or.inl trivial
    | cons j q =>
      rcases Nat.lt_trichotomy i j with h | rfl | h
      · exact .inl (.inl h)
      · rcases ih q with h | rfl | h
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr ⟨rfl, h⟩))
      · exact .inr (.inr (.inl h))

namespace Branching

variable (B : Branching R)

theorem step {i : Nat} (h : B.enabled x i) : R (B.next x i) x :=
  B.steps.mpr ⟨i, h, rfl⟩

def valid (x : X) : List Nat → Prop
  | [] => True
  | i :: p => B.enabled x i ∧ valid (B.next x i) p

@[simp] theorem valid_nil (x : X) : B.valid x [] := trivial
@[simp] theorem valid_cons (x : X) (i : Nat) (p : List Nat) :
    B.valid x (i :: p) ↔ B.enabled x i ∧ B.valid (B.next x i) p := Iff.rfl

abbrev Node (x : X) := {p : List Nat // B.valid x p}

def before (x : X) (p q : B.Node x) : Prop := Before p.val q.val

def root (x : X) : B.Node x := ⟨[], trivial⟩

def push {i : Nat} (h : B.enabled x i) (p : B.Node (B.next x i)) : B.Node x :=
  ⟨i :: p.val, h, p.property⟩

theorem push_lt_root {i : Nat} (h : B.enabled x i) (p : B.Node (B.next x i)) :
    B.before x (B.push h p) (B.root x) := trivial

theorem push_lt_push {i : Nat} (h : B.enabled x i) {p q : B.Node (B.next x i)}
    (h' : B.before (B.next x i) p q) : B.before x (B.push h p) (B.push h q) :=
  .inr ⟨rfl, h'⟩

end Branching


private noncomputable def offset (δ : Nat → Ordinal.{0}) : Nat → Ordinal.{0}
  | 0 => 0
  | i + 1 => offset δ i + δ i

private theorem offset_mono (δ : Nat → Ordinal.{0}) : Monotone (offset δ) :=
  monotone_nat_of_le_succ fun _ => le_self_add

private theorem offset_lt {δ : Nat → Ordinal.{0}} {a : Ordinal.{0}}
    (h : ∀ i, δ i < ω ^ a) (n : Nat) : offset δ n < ω ^ a := by
  induction n with
  | zero => exact opow_pos a omega0_pos
  | succ n ih => exact isPrincipal_add_omega0_opow a ih (h n)

private theorem block_lt {a b : Ordinal.{0}} (h : a < b) :
    ω ^ a + 1 < ω ^ b := by
  have h₁ : ω ^ a < ω ^ b := (isNormal_opow one_lt_omega0).strictMono h
  have h₂ : 1 < ω ^ b :=
    one_lt_opow.mpr ⟨one_lt_omega0, ne_of_gt (lt_of_le_of_lt bot_le h)⟩
  exact isPrincipal_add_omega0_opow b h₁ h₂

namespace Branching

variable (B : Branching R)

private def Coding (x : X) (a : Ordinal.{0}) (f : List Nat → Ordinal.{0}) : Prop :=
  ∀ p, B.valid x p → f p ≤ ω ^ a ∧ ∀ q, B.valid x q → Before p q → f p < f q

/-- Give the empty run value ω^rank. Allocate child i an interval of length
ω^(rank of child i) + 1, after the finitely many smaller codes. -/
private theorem coding (a : Acc R x) : ∃ f, B.Coding x a.rank f := by
  classical
  induction a with
  | intro x acc ih =>
    let a : Acc R x := .intro x acc
    have aux : ∀ i, ∃ f, ∀ h : B.enabled x i,
        B.Coding (B.next x i) (a.inv (B.step h)).rank f := by
      intro i
      by_cases h : B.enabled x i
      · obtain ⟨f, hf⟩ := ih _ (B.step h)
        exact ⟨f, fun _ => hf⟩
      · exact ⟨fun _ => 0, fun hi => (h hi).elim⟩
    let f := fun i => (aux i).choose
    have hf (i : Nat) (h : B.enabled x i) :
        B.Coding (B.next x i) (a.inv (B.step h)).rank (f i) :=
      (aux i).choose_spec h
    let δ : Nat → Ordinal.{0} := fun i =>
      if h : B.enabled x i then ω ^ (a.inv (B.step h)).rank + 1 else 0
    have hδ (i : Nat) : δ i < ω ^ a.rank := by
      dsimp [δ]
      split
      · rename_i h
        exact block_lt (a.rank_lt_of_rel (B.step h))
      · exact opow_pos _ omega0_pos
    let g : List Nat → Ordinal.{0}
      | [] => ω ^ a.rank
      | i :: p => offset δ i + f i p
    have bound (i : Nat) (p : List Nat) (hi : B.enabled x i)
        (hp : B.valid (B.next x i) p) : g (i :: p) < offset δ (i + 1) := by
      change offset δ i + f i p < offset δ i + δ i
      apply add_lt_add_right
      dsimp [δ]
      rw [dif_pos hi, ← Order.succ_eq_add_one, Order.lt_succ_iff]
      exact (hf i hi p hp).1
    refine ⟨g, ?_⟩
    rintro (_ | ⟨i, p⟩) hp
    · exact ⟨le_rfl, fun q _ h => (show False from h).elim⟩
    · obtain ⟨hi, hp⟩ := (B.valid_cons x i p).mp hp
      have root_lt := (bound i p hi hp).trans (offset_lt hδ (i+1))
      refine ⟨root_lt.le, ?_⟩
      rintro (_ | ⟨j, q⟩) hq h
      · exact root_lt
      · change i < j ∨ i = j ∧ Before p q at h
        rcases h with h | ⟨rfl, h⟩
        · exact lt_of_lt_of_le (bound i p hi hp)
            ((offset_mono δ (show i+1 ≤ j from h)).trans le_self_add)
        · exact add_lt_add_right ((hf i hi p hp).2 q ((B.valid_cons _ _ _).mp hq).2 h) _

end Branching


private theorem typein_le_code {A : Type} {r : A → A → Prop} [IsWellOrder A r]
    (f : A → Ordinal.{0}) (h : ∀ p q, r p q → f p < f q) (p : A) :
    typein r p ≤ f p := by
  induction p using (IsWellFounded.wf (r := r)).induction with
  | h p ih =>
    apply le_of_forall_lt
    intro o ho
    obtain ⟨q, rfl⟩ := typein_surj r (ho.trans (typein_lt_type r p))
    have hq := (typein_lt_typein r).mp ho
    exact lt_of_le_of_lt (ih q hq) (h q p hq)

namespace Branching

variable (B : Branching R)

theorem order (a : Acc R x) : IsWellOrder (B.Node x) (B.before x) where
  wf := by
    obtain ⟨f, hf⟩ := B.coding a
    exact Subrelation.wf
      (fun {p q} h => (hf p.val p.property).2 q.val q.property h)
      (InvImage.wf (fun p : B.Node x => f p.val) wellFounded_lt)
  trichotomous p q h k := by
    rcases Before.trichotomy p.val q.val with hp | hp | hp
    · exact (h hp).elim
    · exact Subtype.ext hp
    · exact (k hp).elim

theorem rank_le_code (a : Acc R x) (f : B.Node x → Ordinal.{0})
    (h : ∀ p q, B.before x p q → f p < f q) : a.rank ≤ f (B.root x) := by
  induction a with
  | intro x _ ih =>
    rw [Acc.rank_eq, Ordinal.iSup_le_iff]
    rintro ⟨y, hy⟩
    obtain ⟨i, hi, rfl⟩ := B.steps.mp hy
    apply Order.succ_le_iff.mpr
    exact lt_of_le_of_lt
      (ih _ hy (fun p => f (B.push hi p))
        (fun p q hpq => h _ _ (B.push_lt_push hi hpq)))
      (h _ _ (B.push_lt_root hi _))

/-- The tree rank is at most the position of its root. The root is the
last element of the Kleene–Brouwer order. -/
theorem rank_le_root (a : Acc R x) :
    letI := B.order a
    a.rank ≤ typein (B.before x) (B.root x) := by
  letI := B.order a
  exact B.rank_le_code a _ (fun _ _ h => (typein_lt_typein (B.before x)).mpr h)

theorem type_le (a : Acc R x) :
    letI := B.order a
    type (B.before x) ≤ ω ^ a.rank + 1 := by
  letI := B.order a
  obtain ⟨f, hf⟩ := B.coding a
  apply le_of_forall_lt
  intro o ho
  obtain ⟨p,rfl⟩ := typein_surj (B.before x) ho
  rw [← Order.succ_eq_add_one, Order.lt_succ_iff]
  exact (typein_le_code (r := B.before x) (fun q : B.Node x => f q.val)
    (fun q t h => (hf _ q.property).2 _ t.property h) p).trans (hf _ p.property).1

/-- Bounds hold at every accessible starting point, including leaves,
without assuming a well-founded relation on all states. -/
theorem bounds (a : Acc R x) :
    letI := B.order a
    a.rank < type (B.before x) ∧ type (B.before x) < ω ^ (a.rank + 1) := by
  letI := B.order a
  exact ⟨lt_of_le_of_lt (B.rank_le_root a) (typein_lt_type _ _),
    lt_of_le_of_lt (B.type_le a) (block_lt (by
      rw [← Order.succ_eq_add_one]
      exact Order.lt_succ _))⟩

end Branching

#print axioms Branching.bounds

end OneY.PairPTO.KB
