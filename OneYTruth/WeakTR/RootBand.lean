import OneYTruth.WeakTR.CostInterval

/-! Full ancestors describe the rows in an initial segment of a column. Heights give their order type without counting absent entries. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def Covers (s : ZeroY.Expr) (x y : ℕ) := x = y ∨ full s x y

theorem Covers.height (h : Covers s x y) : ht s x ≤ ht s y := by
  rcases h with rfl|t
  · exact le_rfl
  exact (full_lt t).le

theorem Covers.chain (h : Covers s x y) (t : Covers s y z) : Covers s x z := by
  rcases h with rfl|p
  · exact t
  rcases t with rfl|q
  · exact .inr p
  exact .inr (extend p q)

theorem Covers.sorted (p : Covers s x z) (q : Covers s y z) :
    x < y ↔ ht s x < ht s y := by
  have a : Origin s (ht s x) x z := ⟨rfl,p⟩
  have b : Origin s (ht s y) y z := ⟨rfl,q⟩
  refine ⟨fun l => ?_,fun t => (a.nested b t).1⟩
  rcases lt_trichotomy (ht s x) (ht s y) with t|t|t
  · exact t
  · rw [t] at a
    exact (l.ne (a.unique b)).elim
  exact (l.asymm (b.nested a t).1).elim

theorem Covers.converse (p : Covers s x z) (q : Covers s y z) (l : x < y) :
    full s x y :=
  (Origin.nested (show Origin s (ht s x) x z from ⟨rfl,p⟩)
    (show Origin s (ht s y) y z from ⟨rfl,q⟩) ((p.sorted q).mp l)).2

theorem Covers.below (p : Covers s x y) (l : x < y) :
    ∃ z, Covers s z y ∧ ht s z = ht s x + 1 ∧ full s x z := by
  have q := (p.sorted (Or.inl rfl)).mp l
  obtain ⟨z,h⟩ := Origin.exists_at (s:=s) (y:=y) (i:=ht s x+1) q
  exact ⟨z,h.2,h.1,(Origin.nested (show Origin s (ht s x) x y from ⟨rfl,p⟩)
      h (Nat.lt_succ_self _)).2⟩

#print axioms Covers.sorted
#print axioms Covers.below

end Seed

end OneY.WeakTR
