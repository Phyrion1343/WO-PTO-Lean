import Mathlib.Order.Basic
import Mathlib.Data.Set.Basic

/-!
# Arithmetic with a possibly nonstandard number sort

The admitted predicates and functions are the Henkin sets and their total
single-valued graphs. A binary formula is tested by substitution of any two
admitted unary functions. Because of pairing, the graph and projection
clauses only require arithmetic comprehension. All quantifiers used for
these closures range over numbers. No induction over arbitrary subsets of
the external carrier, or standardness of that carrier, is assumed.

The finite sequence primitive only has to support appending one number.
Its total lookup function can have arbitrary values beyond the used length.
-/
namespace OneY.PairPTO.ACA.Geo

structure Model (N : Type) [LinearOrder N] [Zero N] where
  set : (N → Prop) → Prop
  fn : (N → N) → Prop
  S : N → N
  zero : ∀ n : N, 0 ≤ n
  next : ∀ i j : N, S i ≤ j ↔ i < j
  ind : ∀ {p}, set p → p 0 → (∀ i, p i → p (S i)) → ∀ i, p i
  ident : fn (fun i => i)
  const : ∀ n, fn (fun _ => n)
  succ : ∀ {f}, fn f → fn (fun i => S (f i))
  comp : ∀ {f g}, fn f → fn g → fn (fun i => f (g i))
  subst : ∀ {p f}, set p → fn f → set (fun i => p (f i))
  conj : ∀ {p q}, set p → set q → set (fun i => p i ∧ q i)
  neg : ∀ {p}, set p → set (fun i => ¬ p i)
  le : ∀ {f g}, fn f → fn g → set (fun i => f i ≤ g i)
  proj : ∀ {p : N → N → Prop},
    (∀ {f g}, fn f → fn g → set (fun i => p (f i) (g i))) → set (fun x => ∃ y, p x y)
  graph : ∀ {u : N → N},
    (∀ {f g}, fn f → fn g → set (fun i => u (f i) = g i)) → fn u
  pair : N → N → N
  left : N → N
  right : N → N
  pair_fn : ∀ {f g}, fn f → fn g → fn (fun i => pair (f i) (g i))
  left_fn : fn left
  right_fn : fn right
  fst : ∀ i j, left (pair i j) = i
  snd : ∀ i j, right (pair i j) = j
  atIndex : N → N → N
  index_fn : ∀ {f g}, fn f → fn g → fn (fun i => atIndex (f i) (g i))
  append : ∀ c n x, ∃ d, atIndex d n = x ∧ ∀ i, i < n → atIndex d i = atIndex c i

variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}

abbrev Ad (M : Model N) (p : N → Prop) : Prop := M.set p
abbrev Fn (M : Model N) (f : N → N) : Prop := M.fn f
def Bin (M : Model N) (r : N → N → Prop) : Prop :=
  ∀ {f g}, Fn M f → Fn M g → Ad M (fun i => r (f i) (g i))
def TI (M : Model N) (r : N → N → Prop) : Prop :=
  ∀ p, Ad M p → (∀ i, (∀ j, r j i → p j) → p i) → ∀ i, p i

namespace Ad
variable {p q : N → Prop} {f : N → N}

theorem of_eq (h : Ad M p) (e : ∀ i, p i ↔ q i) : Ad M q :=
  (show p = q from funext fun i => propext (e i)) ▸ h

theorem neg (h : Ad M p) : Ad M (fun i => ¬ p i) := M.neg h

theorem and (h : Ad M p) (g : Ad M q) : Ad M (fun i => p i ∧ q i) := M.conj h g

theorem imp (h : Ad M p) (g : Ad M q) : Ad M (fun i => p i → q i) :=
  (h.and g.neg).neg.of_eq (fun _ => by simp)

theorem subst (h : Ad M p) (g : Fn M f) : Ad M (fun i => p (f i)) := M.subst h g

end Ad

namespace Fn
variable {f g : N → N}

theorem comp (h : Fn M f) (k : Fn M g) : Fn M (fun i => f (g i)) := M.comp h k
theorem succ (h : Fn M f) : Fn M (fun i => M.S (f i)) := M.succ h
theorem le (h : Fn M f) (k : Fn M g) : Ad M (fun i => f i ≤ g i) := M.le h k
theorem lt (h : Fn M f) (k : Fn M g) : Ad M (fun i => f i < g i) :=
  (h.succ.le k).of_eq (fun _ => M.next _ _)
theorem eq (h : Fn M f) (k : Fn M g) : Ad M (fun i => f i = g i) :=
  ((h.le k).and (k.le h)).of_eq (fun _ => le_antisymm_iff.symm)
theorem pair (h : Fn M f) (k : Fn M g) : Fn M (fun i => M.pair (f i) (g i)) := M.pair_fn h k
theorem idx (h : Fn M f) (k : Fn M g) : Fn M (fun i => M.atIndex (f i) (g i)) := M.index_fn h k

end Fn

namespace Model

variable (M : Model N)
theorem idFn : Fn M (fun i => i) := M.ident
theorem K (a : N) : Fn M (fun _ => a) := M.const a

theorem ex {p : N → N → Prop}
    (h : ∀ {g f}, Fn M g → Fn M f → Ad M (fun i => p (g i) (f i))) :
    Ad M (fun x => ∃ y, p x y) :=
  M.proj (p := p) (fun hg hf => h hg hf)

theorem all {p : N → N → Prop}
    (h : ∀ {g f}, Fn M g → Fn M f → Ad M (fun i => p (g i) (f i))) :
    Ad M (fun x => ∀ y, p x y) :=
  (M.ex (p := fun i j => ¬ p i j) (fun hg hf => (h hg hf).neg)).neg.of_eq (fun _ => by simp)

theorem lt_next (i : N) : i < M.S i := (M.next _ _).mp le_rfl

theorem lt_next_iff {i j : N} : i < M.S j ↔ i ≤ j := by
  rw [← not_le, M.next, not_lt]

theorem cleave {i j : N} (h : i < M.S j) : i < j ∨ i = j :=
  lt_or_eq_of_le (M.lt_next_iff.mp h)

theorem least {p : N → Prop} (h : Ad M p) (r : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  by_contra fail
  have t : Ad M (fun i => ∀ j, j < i → ¬ p j) :=
    M.all (p := fun i j => j < i → ¬ p j) (fun hi hj => (hj.lt hi).imp (h.subst hj).neg)
  have none := M.ind t (fun j hj => (not_lt_of_ge (M.zero j) hj).elim)
    (fun i ih j hj => by
      rcases M.cleave hj with lt | rfl
      · exact ih j lt
      · exact fun g => fail ⟨j,g,fun k b => le_of_not_gt (fun gt => ih k gt b)⟩)
  obtain ⟨i,hi⟩ := r
  exact none (M.S i) i (M.lt_next i) hi

end Model
end OneY.PairPTO.ACA.Geo
