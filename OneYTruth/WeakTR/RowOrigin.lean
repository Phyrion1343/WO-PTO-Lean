import OneYTruth.WeakTR.GuardedRun

/-! The unique source at each live row. Origins agree along a higher edge, including equality at the upper endpoint. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def Origin (s : ZeroY.Expr) (i x y : ℕ) := ht s x = i ∧ (x = y ∨ full s x y)

namespace Origin

theorem self (s : ZeroY.Expr) (x : ℕ) : Origin s (ht s x) x x := ⟨rfl,.inl rfl⟩

theorem edge (h : Origin s i x y) (d : anc s j y z) (p : i ≤ j) :
    Origin s i x z := by
  obtain ⟨rfl,rfl|g⟩ := h
  · exact ⟨rfl,.inr (down d p)⟩
  exact ⟨rfl,.inr (g.trans (down d p))⟩

theorem unique (h : Origin s i x y) (d : Origin s i z y) : x = z := by
  obtain ⟨a,rfl|g⟩ := h <;> obtain ⟨q,rfl|t⟩ := d
  · rfl
  · have := full_lt t; omega
  · have := full_lt g; omega
  rcases lt_trichotomy x z with w|w|w
  · have := full_lt (heads g t w); omega
  · exact w
  have := full_lt (heads t g w); omega

theorem exists_at (l : i ≤ ht s y) : ∃ x, Origin s i x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases l.eq_or_lt with l|l
    · exact ⟨y,l.symm,.inl rfl⟩
    obtain ⟨p,g⟩ := (level (word s) 0).parent_exists i y l
    have d : anc s i p y := .direct g
    obtain ⟨x,u⟩ := ih p d.lt (floor_le d).1
    exact ⟨x,u.edge d le_rfl⟩

theorem back (h : Origin s i x z) (d : anc s j y z) (p : i ≤ j) :
    Origin s i x y := by
  obtain ⟨a,q⟩ := exists_at (p.trans (floor_le d).1)
  exact (q.edge d p).unique h ▸ q

theorem lt (h : Origin s i x y) (d : i < ht s y) : x < y := by
  rcases h.2 with rfl|p
  · exact (lt_irrefl _ (h.1.trans_lt d)).elim
  exact p.lt

theorem earlier (h : Origin s i x y) (k : Origin s j z y) (d : i < j) :
    Origin s i x z := by
  rcases k.2 with rfl|t
  · exact h
  exact h.back t (d.le.trans_eq k.1.symm)

theorem cold (h : Origin s i x y) (d : Hit s 0 k c) (l : b ≤ N) (v : y < last s) :
    Origin (expand s N) i (column d b x) (column d b y) := by
  rcases h.2 with rfl|t
  · exact ⟨(Cold.profile d l v).1.trans h.1,.inl rfl⟩
  exact ⟨(Cold.profile d l (t.lt.trans v)).1.trans h.1,.inr (Cold.allRows d t l v)⟩

#print axioms exists_at
#print axioms cold
end Origin

end Seed

end OneY.WeakTR
