import OneYTruth.WeakTR.ReadySeed

/-! One real top payment. The seam inherits its bottom parent from the former terminal. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

abbrev last (s : ZeroY.Expr) := s.values.length-1
abbrev ht (s : ZeroY.Expr) := height (word s).row
abbrev top (s : ZeroY.Expr) := topValue (word s).row
abbrev par (s : ZeroY.Expr) (i : ℕ) := (band s 0 i).forest.parent
abbrev anc (s : ZeroY.Expr) (i : ℕ) := (band s 0 i).forest.Ancestor
abbrev full (s : ZeroY.Expr) (x y : ℕ) := anc s (ht s x) x y

theorem Chip.of_top (l : Seed.ht s x = H) (v : Seed.top s x = z)
    (q : par s 0 x = some p) (t : ∀ r, 0 < r → r < H → par s r x = some a) :
    Chip s x H z p a := by
  refine ⟨l,?_,q,t⟩
  change (rows (word s).row H).value x = z
  rw [← l]
  exact v

structure Hot (s : ZeroY.Expr) (a H p : ℕ) : Prop where
  pos : 0 < H
  base : ht s a = H
  head : top s a = 1
  leaf : Chip s (last s) (H+1) 2 p a

theorem Loaded.heats (d : Loaded m s) : Hot s 7 2 (f m) :=
  ⟨by decide,d.head.ht,d.head.top,by rw [Seed.last,d.last]; exact d.last_leaf⟩

namespace Hot
variable (h : Hot s a H p)
include h

theorem hit : Hit s 1 0 a := Seed.leaf h.leaf h.pos h.base h.head

theorem lt : a < last s := (band s 0 H).forest.parent_left (h.leaf.inner H h.pos (by omega))

abbrev ctx := badAtLowerContext (word s) h.hit (show 0 < 1 by decide)
abbrev atCol := column h.hit

theorem floor : h.ctx.floor = H := h.base

theorem rise : h.ctx.rise = 1 := by
  change ht s (last s) - h.ctx.floor = 1
  rw [h.floor,show ht s (last s) = H+1 from h.leaf.ht,Nat.add_sub_cancel_left]

theorem shift (b) (l : a ≤ x) : h.atCol b x = x + b*(last s-a) :=
  (cut h.hit).parentCopy_bad b l

theorem in_range (l : b ≤ N) (d : x < last s) :
    h.atCol b x < (expand s N).values.length := by
  rw [h.hit.width]
  exact column_lt h.hit l d

theorem height (l : b ≤ N) (d : x < last s) :
    ht (expand s N) (h.atCol b x) =
      if h.ctx.InCone x then ht s x+b else ht s x := by
  refine (expandValues_height_of_badRoot s.values s.legal N h.hit.search 0 (h.in_range l d)).trans ?_
  change h.ctx.height (h.ctx.coordinates.parentCopy b x) = _
  rw [h.ctx.height_parentCopy d.le,h.rise,Nat.mul_one]
  rfl

theorem tip (l : b ≤ N) (d : x < last s) :
    top (expand s N) (h.atCol b x) = top s x :=
  (column_rows h.hit l d 0 0 (fun _ => le_rfl)).1

theorem parent (l : b ≤ N) (d : a < x) (e : x ≤ last s)
    (j : x = last s → b < N) (r : ℕ) :
    par (expand s N) r (h.atCol b x) =
    h.ctx.parent r (h.ctx.coordinates.encode x b) := by
  have t : h.atCol b x < (expand s N).values.length := by
    rcases e.eq_or_lt with v|v
    · have w := Nat.mul_le_mul_right (last s-a) (j v)
      rw [h.shift _ d.le,h.hit.width]
      rw [Nat.succ_mul] at w
      unfold last at *
      omega
    exact h.in_range l v
  refine (expandValues_parent_of_badRoot s.values s.legal N h.hit.search 0 r t).trans ?_
  change h.ctx.parent r (h.atCol b x) = _
  rw [h.shift _ d.le]
  rfl

theorem inside (u : Chip s x (H+1) z y a) : h.ctx.InCone x := by
  have hp : (h.ctx.mountain.row h.ctx.floor).parent x = some a := by
    rw [h.floor]; exact u.inner H h.pos (Nat.lt_succ_self _)
  exact ⟨(h.ctx.mountain.parent_source hp).le,
    ((h.ctx.mountain.row _).root_of_parent_some hp).trans h.ctx.root_inCone.2⟩

end Hot
#print axioms Hot.parent

end Seed

end OneY.WeakTR
