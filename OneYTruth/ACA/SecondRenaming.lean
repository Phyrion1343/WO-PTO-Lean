import OneYTruth.ACA.Second
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.DeriveCountable

/-! Finite support of free variables, fresh renamings and their inverses. -/
namespace OneY.PairPTO.ACA.Second

deriving instance Countable for Formula

namespace Formula
open Function

def bound : Formula → Nat
  | .eq x y | .rel _ x y | .mem x y => max (x+1) (y+1)
  | .neg p => p.bound
  | .and p q => max p.bound q.bound
  | .ex x p | .exSet x p => max (x+1) p.bound

theorem free_lt {s : Bool} {x : Nat} {p : Formula} (h : p.free s x) :
    x < p.bound := by
  induction p with
  | eq | rel | mem => cases s <;> simp [free, bound] at * <;> omega
  | neg _ ih => exact ih h
  | and _ _ ih jh =>
    rcases h with h | h
    · exact (ih h).trans_le (le_max_left _ _)
    · exact (jh h).trans_le (le_max_right _ _)
  | ex _ _ ih | exSet _ _ ih => exact (ih h.2).trans_le (le_max_right _ _)

private theorem fresh_image (p : Formula) (s : Bool) (f : Nat → Nat) :
    ∃ y, ∀ i, p.free s i → f i ≠ y := by
  have bound_image (n : Nat) : ∃ y, ∀ i, i < n → f i < y := by
    induction n with
    | zero => exact ⟨0,fun i h => (Nat.not_lt_zero i h).elim⟩
    | succ n ih =>
      obtain ⟨y,h⟩ := ih
      refine ⟨max y (f n+1), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t|rfl
      · exact (h i t).trans_le (le_max_left _ _)
      · exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  obtain ⟨y,h⟩ := bound_image p.bound
  exact ⟨y,fun i hi => (h i (free_lt hi)).ne⟩

theorem ren_exists (p : Formula) (f g : Nat → Nat) : ∃ q, Ren f g p q := by
  induction p generalizing f g with
  | eq => exact ⟨_,.eq⟩
  | rel => exact ⟨_,.rel⟩
  | mem => exact ⟨_,.mem⟩
  | neg _ ih =>
    obtain ⟨q,h⟩ := ih f g
    exact ⟨_,.neg h⟩
  | and _ _ ih jh =>
    obtain ⟨p,h⟩ := ih f g
    obtain ⟨q,k⟩ := jh f g
    exact ⟨_,.and h k⟩
  | ex x p ih =>
    obtain ⟨y,hy⟩ := fresh_image p false f
    obtain ⟨q,h⟩ := ih (update f x y) g
    exact ⟨_,.ex (fun i hi _ => hy i hi) h⟩
  | exSet x p ih =>
    obtain ⟨y,hy⟩ := fresh_image p true g
    obtain ⟨q,h⟩ := ih f (update g x y)
    exact ⟨_,.exSet (fun i hi _ => hy i hi) h⟩

def depth : Formula → Nat
  | .eq .. | .rel .. | .mem .. => 0
  | .neg p | .ex _ p | .exSet _ p => p.depth + 1
  | .and p q => max p.depth q.depth + 1

theorem Ren.depth_eq {f g : Nat → Nat} {p q : Formula} (h : Ren f g p q) : p.depth = q.depth := by
  induction h <;> simp_all only [depth]

/-- Where the proposed renaming agrees with a permutation on the free
variables, take that permutation on all binders as well. -/
def perm (a b : Equiv.Perm Nat) : Formula → Formula
  | .eq x y => .eq (a x) (a y)
  | .rel r x y => .rel r (a x) (a y)
  | .mem x X => .mem (a x) (b X)
  | .neg p => .neg (p.perm a b)
  | .and p q => .and (p.perm a b) (q.perm a b)
  | .ex x p => .ex (a x) (p.perm a b)
  | .exSet X p => .exSet (b X) (p.perm a b)

theorem perm_inv (p : Formula) (a b : Equiv.Perm Nat) :
    (p.perm a b).perm a.symm b.symm = p := by
  induction p <;> simp_all [perm]

theorem free_perm (p : Formula) (a b : Equiv.Perm Nat) (s : Bool) (x : Nat) :
    (p.perm a b).free s (if s then b x else a x) ↔ p.free s x := by
  cases s <;> induction p <;> simp_all [perm, free]

theorem ren_perm (p : Formula) (a b : Equiv.Perm Nat) {f g : Nat → Nat}
    (ha : ∀ i, p.free false i → f i = a i) (hb : ∀ i, p.free true i → g i = b i) :
    Ren f g p (p.perm a b) := by
  induction p generalizing f g with
  | eq x y | rel _ x y =>
    rw [perm, ← ha x ⟨rfl,.inl rfl⟩, ← ha y ⟨rfl,.inr rfl⟩]
    constructor
  | mem x X =>
    rw [perm, ← ha x rfl, ← hb X rfl]
    exact .mem
  | neg _ ih => exact .neg (ih ha hb)
  | and _ _ ih jh =>
    exact .and (ih (fun i h => ha i (.inl h)) (fun i h => hb i (.inl h)))
      (jh (fun i h => ha i (.inr h)) (fun i h => hb i (.inr h)))
  | ex x p ih =>
    refine .ex (fun i hi h => ?_) (ih ?_ fun i hi => hb i ⟨by simp,hi⟩)
    · rw [ha i ⟨fun _ => h, hi⟩]
      exact a.injective.ne h
    · intro i hi
      by_cases t : i = x
      · subst i; simp
      · rw [update_of_ne t]
        exact ha i ⟨fun _ => t,hi⟩
  | exSet X p ih =>
    refine .exSet (fun i hi h => ?_) (ih (fun i hi => ha i ⟨by simp,hi⟩) ?_)
    · rw [hb i ⟨fun _ => h, hi⟩]
      exact b.injective.ne h
    · intro i hi
      by_cases t : i = X
      · subst i; simp
      · rw [update_of_ne t]
        exact hb i ⟨fun _ => t,hi⟩

private theorem agree_swap {p : Formula} {s : Bool} {x y : Nat}
    (h : ¬p.free s y) (i : Nat) (hi : p.free s i) : update id x y i = Equiv.swap x y i := by
  by_cases t : i = x
  · subst i; simp
  · rw [update_of_ne t, Equiv.swap_apply_of_ne_of_ne t (by rintro rfl; exact h hi)]
    rfl

theorem fresh_num (p : Formula) (x y : Nat) (h : ¬p.free false y) :
    ∃ q, Ren (update id x y) id p q ∧ Ren (update id y x) id q p ∧ ¬q.free false x := by
  let a := Equiv.swap x y
  let b := Equiv.refl Nat
  let q := p.perm a b
  have u : ¬q.free false x := by
    have e := p.free_perm a b false y
    simpa [a,b,q] using mt e.mp h
  refine ⟨q,p.ren_perm a b (agree_swap h) (fun _ _ => rfl),?_,u⟩
  have t : Ren (update id y x) id q (q.perm a.symm b.symm) :=
    q.ren_perm a.symm b.symm (fun i hi => by
      simpa [a, Equiv.swap_comm y x] using agree_swap (x := y) u i hi) (fun _ _ => rfl)
  rwa [show q.perm a.symm b.symm = p from perm_inv p a b] at t

theorem fresh_set (p : Formula) (x y : Nat) (h : ¬p.free true y) :
    ∃ q, Ren id (update id x y) p q ∧ Ren id (update id y x) q p ∧ ¬q.free true x := by
  let a := Equiv.refl Nat
  let b := Equiv.swap x y
  let q := p.perm a b
  have u : ¬q.free true x := by
    have e := p.free_perm a b true y
    simpa [a,b,q] using mt e.mp h
  refine ⟨q,p.ren_perm a b (fun _ _ => rfl) (agree_swap h),?_,u⟩
  have t : Ren id (update id y x) q (q.perm a.symm b.symm) :=
    q.ren_perm a.symm b.symm (fun _ _ => rfl) (fun i hi => by
      simpa [b, Equiv.swap_comm y x] using agree_swap (x := y) u i hi)
  rwa [show q.perm a.symm b.symm = p from perm_inv p a b] at t

end Formula
end OneY.PairPTO.ACA.Second
