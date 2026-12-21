import OneYTruth.WeakTR.VirtualCopy

/-! Both row numbers and predecessor columns are strictly bounded by the current target, including the virtual terminal. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem bounded_height (s : ZeroY.Expr) (y : ℕ) : ht s y ≤ y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_contra! t
    obtain ⟨x,e⟩ := (level (word s) 0).parent_exists y y t
    have a : anc s y x y := .direct e
    exact a.lt.not_ge ((floor_le a).1.trans (ih x a.lt))

theorem bounded_parent (e : par s i y = some x) : x < y ∧ i < y := by
  have a : anc s i x y := .direct e
  exact ⟨a.lt,(floor_le a).2.trans_le (bounded_height _ _)⟩

namespace Cold
variable (h : Hit s 0 k c)
include h

theorem bounds (v : y ≤ finish h n) (e : frame h n i y = some x) :
    x < y ∧ i < y := by
  rcases v.eq_or_lt with rfl|t
  · rw [virtual] at e
    obtain ⟨z,g,rfl⟩ := Option.map_eq_some_iff.mp e
    have b := bounded_parent g
    refine ⟨mono h _ b.1,?_⟩
    rw [finish,move h (cut_left h).le]
    omega
  rw [frame,if_pos t] at e
  exact bounded_parent e

theorem recover (n i : ℕ) (v : y ≤ finish h (n+1)) (e : frame h (n+1) i y = some x) :
    let d := column h n c
    let u := finish h n
    (y < u ∧ frame h n i y = some x) ∨
    (y = u ∧ i < k ∧ frame h n i u = some x) ∨
    (∃ z w, d ≤ w ∧ w ≤ u ∧ frame h n i w = some z ∧
      place d u z = x ∧ place d u w = y) := by
  dsimp only
  rcases lt_or_ge y (finish h n) with l|l
  · exact .inl ⟨l,(keep_before h n i l).symm.trans e⟩
  by_cases a : y = finish h n ∧ i < k
  · obtain ⟨rfl,t⟩ := a
    exact .inr (.inl ⟨rfl,t,(new_low h n t).symm.trans e⟩)
  have l' : column h (n+1) c ≤ y := by rw [next]; exact l
  obtain ⟨w,u,b,rfl⟩ := strip h (n+1) l' v
  have z : column h n w ≠ column h n c ∨ k ≤ i := by
    by_cases m : w = c
    · subst w
      exact .inr (le_of_not_gt fun t => a ⟨next h n,t⟩)
    exact .inl ((mono h n).injective.ne m)
  have g := (mono h n).monotone u
  have j := (mono h n).monotone b
  have t := copy h n i g j z
  dsimp only at t
  rw [place_column] at t
  obtain ⟨r,q,f⟩ := Option.map_eq_some_iff.mp (t.symm.trans e)
  exact .inr (.inr ⟨r,_,g,j,q,f,place_column h _ _⟩)

#print axioms recover
#print axioms bounds
end Cold

end Seed

end OneY.WeakTR
