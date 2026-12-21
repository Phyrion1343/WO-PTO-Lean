import OneYTruth.WeakTR.ColdShape

/-! No new positive reference to a column of value two arises in a lift of positive height. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Hot.leg_source (h : Hot s c H p) (l : b ≤ N) (v : x < last s) (e : x ≠ c)
    (r : 0 < i) (t : par (expand s N) i (h.atCol b x) = some y) :
    ∃ j, 0 < j ∧ (par s j x).map (h.atCol b) = some y := by
  have transfer (j) (m : H ≤ j) (k : h.ctx.InCone x)
      (w : ((h.ctx.mountain.row j).parent x).map
        (fun z => z+b*h.ctx.coordinates.length) = some y) :
      ∃ j, 0 < j ∧ (par s j x).map (h.atCol b) = some y := by
    obtain ⟨z,u,rfl⟩ := Option.map_eq_some_iff.mp w
    have a := (h.same_cone (show anc s j z x from .direct u) m).mpr k
    exact ⟨j,h.pos.trans_le m,Option.map_eq_some_iff.mpr
      ⟨z,u,h.shift _ (h.ctx.root_le_of_inCone a)⟩⟩
  by_cases k : h.ctx.InCone x
  · have a := ((h.cone_iff.mp k).resolve_left e).lt
    rw [h.parent l a v.le (fun g => (v.ne g).elim)] at t
    rcases lt_or_ge i H with q|q
    · rw [h.ctx.parent_encode_low a v.le (h.floor.symm ▸ q : i < h.ctx.floor) b] at t
      exact ⟨i,r,t⟩
    by_cases g : i ≤ H+b
    · rw [h.ctx.parent_encode_reference a v.le k b (by rw [h.floor]; exact q)
        (by rw [h.floor,h.rise,Nat.mul_one]; exact g)] at t
      exact transfer _ h.floor.ge k t
    have t₀ : i = (i-b)+b*h.ctx.rise := by rw [h.rise,Nat.mul_one]; omega
    rw [t₀,h.ctx.parent_encode_lifted a v.le k (by rw [h.floor]; omega) b] at t
    exact transfer (i-b) (by omega) k t
  rw [h.raw _ v l] at t
  exact ⟨i,r,(h.ctx.parent_outside_all (r:=i) v.le k b).symm.trans t⟩

theorem Shape.hot (d : Shape s) (h : Hot s c H p) (N : ℕ) : Shape (expand s N) := by
  have len : last s < s.values.length := by have := lt_last h.lt; omega
  constructor
  · intro y w
    obtain ⟨b,x,l,v,rfl⟩ := old_column h.hit w
    rcases d.tip _ (v.trans len) with q|⟨a,q⟩
    · exact .inl ((h.tip l v).trans q)
    exact .inr ⟨_,q.hot h l v⟩
  intro i y z r w e
  obtain ⟨b,x,l,v,rfl⟩ := old_column h.hit w
  by_cases m : x = c
  case neg =>
    obtain ⟨j,t,u⟩ := h.leg_source l v m r e
    exact d.read t (v.trans len) (fun _ j => h.tip l (j.trans v)) u
  subst x
  cases b with
  | zero =>
    rw [show column h.hit 0 c = c from h.root_zero] at e
    have z₀ : par s i c = some z := (((frozen s N).rows i).2 _ v).trans e
    have u : anc s i z c := .direct z₀
    exact ((frozen s N).topValue (u.lt.trans v)).symm.trans (d.target _ _ _ r (v.trans len) z₀)
  | succ b =>
    have q : i < ht (expand s N) (h.root (b+1)) := (floor_le
      (show anc (expand s N) i z (h.root (b+1)) from .direct e)).2
    rw [h.root_height l] at q
    have m := Option.some.inj (e.symm.trans ((h.seam l).inner _ r q))
    rw [m]
    exact h.root_top (Nat.le_of_succ_le l)

#print axioms Shape.hot

end Seed

end OneY.WeakTR
