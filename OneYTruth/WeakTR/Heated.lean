import OneYTruth.WeakTR.Heat

/-! All raised edges of the leaves, all new reference rows, and the seam at every copy. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

namespace Hot
variable (h : Hot s a H p)
include h

theorem leaf_legs (v : Chip s x (H+1) z y a) (l : b ≤ N) (e : x ≤ last s)
    (j : x = last s → b < N) :
    par (expand s N) 0 (h.atCol b x) = some (h.atCol b y) ∧
    ∀ r, 0 < r → r ≤ H+b → par (expand s N) r (h.atCol b x) = some (h.atCol b a) := by
  have d : a < x := (band s 0 H).forest.parent_left (v.inner _ h.pos (by omega))
  have low (r : ℕ) (u : r < H) :
      par (expand s N) r (h.atCol b x) = (par s r x).map (h.atCol b) := by
    rw [h.parent l d e j]
    exact h.ctx.parent_encode_low d e (by rw [h.floor]; exact u) b
  refine ⟨(low 0 h.pos).trans (by rw [show par s 0 x = some y from v.bottom]; rfl),
    fun r u w => ?_⟩
  rcases lt_or_ge r H with t|t
  · rw [low _ t,show par s r x = some a from v.inner _ u (by omega)]
    rfl
  have g : (h.ctx.mountain.row h.ctx.floor).parent x = some a := by
    rw [h.floor]; exact v.inner _ h.pos (by omega)
  rw [h.parent l d e j,h.ctx.parent_encode_reference d e (h.inside v) b
    (by rw [h.floor]; exact t) (by rw [h.floor,h.rise,Nat.mul_one]; exact w),g,Option.map_some,
    h.shift _ le_rfl]
  rfl

theorem lifted (v : Chip s x (H+1) z y a) (l : b ≤ N) (e : x < last s) :
    Chip (expand s N) (h.atCol b x) (H+b+1) z (h.atCol b y) (h.atCol b a) := by
  obtain ⟨u,w⟩ := h.leaf_legs v l e.le (fun q => (e.ne q).elim)
  refine Chip.of_top ?_ ((h.tip l e).trans v.top) u (fun r t j => w r t (by omega))
  rw [h.height l e,if_pos (h.inside v),show ht s x = H+1 from v.ht]
  omega

theorem seam_eq (b : ℕ) : h.atCol (b+1) a = h.atCol b (last s) := by
  have := h.lt
  rw [h.shift _ le_rfl,h.shift _ this.le,Nat.succ_mul]
  omega

theorem seam (u : b < N) :
    Chip (expand s N) (h.atCol (b+1) a) (H+b+1) 1 (h.atCol b p) (h.atCol b a) := by
  have v := h.leaf_legs h.leaf u.le le_rfl (fun _ => u)
  refine Chip.of_top ?_ ((h.tip u h.lt).trans h.head) ?_ ?_
  · rw [h.height u h.lt,if_pos (show h.ctx.InCone a from h.ctx.root_inCone),h.base]; omega
  · rw [h.seam_eq]; exact v.1
  rw [h.seam_eq]
  exact fun r j l => v.2 r j (by omega)

theorem still (v : Chip s x i z y j) (low : i ≤ H) (d : a < x)
    (e : x < last s) (l : b ≤ N) :
    Chip (expand s N) (h.atCol b x) i z (h.atCol b y) (h.atCol b j) := by
  have m (r : ℕ) (u : r < H) :
      par (expand s N) r (h.atCol b x) = (par s r x).map (h.atCol b) := by
    rw [h.parent l d e.le (fun q => (e.ne q).elim)]
    exact h.ctx.parent_encode_low d e.le (by rw [h.floor]; exact u) b
  refine Chip.of_top ?_ ((h.tip l e).trans v.top) ?_ ?_
  · have out : ¬h.ctx.InCone x := fun c =>
      (h.ctx.height_lt_of_inCone c d).not_ge (show ht s x ≤ h.ctx.floor from
        v.ht.trans_le (low.trans_eq h.floor.symm))
    rw [h.height l e,if_neg out]; exact v.ht
  · rw [m 0 h.pos,show par s 0 x = some y from v.bottom]; rfl
  intro r t w
  rw [m _ (by omega),show par s r x = some j from v.inner r t w]; rfl

end Hot
#print axioms Hot.lifted
#print axioms Hot.seam
#print axioms Hot.still

end Seed

end OneY.WeakTR
