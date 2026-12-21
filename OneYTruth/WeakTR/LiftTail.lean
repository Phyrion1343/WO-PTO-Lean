import OneYTruth.WeakTR.RaisedRefs

/-! A marked column has one extra row at the common floor. Marks can be read off the heights of the two actual diagrams. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def marked (s u : ZeroY.Expr) (b x : ℕ) := ht s x < ht u (x+b)

def levelAt (s u : ZeroY.Expr) (b H x i : ℕ) :=
  if ht s x < ht u (x+b) then skipRow H i else i

structure LiftTail (s u : ZeroY.Expr) (a b H : ℕ) : Prop where
  base : a ≤ s.values.length
  size : u.values.length = s.values.length+b
  tip : ∀ x, a ≤ x → x < s.values.length → top u (x+b) = top s x
  rise : ∀ x, a ≤ x → x < s.values.length →
    ht u (x+b) = ht s x ∨ (H ≤ ht s x ∧ ht u (x+b) = ht s x+1)
  parent : ∀ x, a ≤ x → x < s.values.length → ∀ i,
    localRef (a+b) (par u (levelAt s u b H x i) (x+b)) = localRef a (par s i x)
  uniform : ∀ x y, a ≤ x → y < s.values.length → anc s H x y →
    (marked s u b x ↔ marked s u b y)

theorem Hot.mask (d : Hot s c H p) (v : c ≤ x) (w : x < last s) (l : j ≤ N) :
    marked (expand s N) (expand s (N+1)) (last s-c) (d.atCol j x) ↔ d.ctx.InCone x := by
  unfold marked
  rw [(d.offset v w l).2]
  split <;> simp_all

theorem Hot.cover_offset (d : Hot s c H p) (v : c ≤ y)
    (w : y < (expand s N).values.length) :
    ∃ j x, j ≤ N ∧ c ≤ x ∧ x < last s ∧ d.atCol j x = y := by
  obtain ⟨j,x,l,r,rfl⟩ := old_column d.hit w
  exact ⟨j,x,l,le_of_not_gt (fun t => v.not_gt
    (((cut d.hit).parentCopy_good j t).trans_lt t)),r,rfl⟩

#print axioms Hot.mask
#print axioms Hot.cover_offset

end Seed

end OneY.WeakTR
