import OneYTruth.WeakTR.LiftTail

/-! The marked columns in the shorter history are exactly those with the original floor and root. This remains true across every copy boundary. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Hot
variable (d : Hot s c H p)
include d

theorem origin_mask (_v : c ≤ x) (w : x < last s) (l : j ≤ N) :
    d.ctx.InCone x ↔ Origin (expand s N) H c (d.atCol j x) := by
  constructor
  · intro q
    cases j with
    | zero =>
      have g : Origin s H c x := ⟨d.base,(d.cone_iff.mp q).imp_left Eq.symm⟩
      have e := d.lifted_origin l w q (le_refl H) g
      rwa [Nat.add_zero,show d.atCol 0 c = c from d.root_zero] at e
    | succ j =>
      have e := d.extra_origin l w q (Nat.succ_pos j)
      rwa [Nat.add_zero,d.root_zero] at e
  intro g
  rcases d.read_origin l w g with ⟨z,r,_,e⟩|t|t
  · have z₀ : z = c := by
      rcases lt_or_ge z c with q|q
      · rw [show d.atCol j z = z from (cut d.hit).parentCopy_good _ q] at e
        omega
      rw [d.shift _ q] at e
      omega
    subst z
    exact d.cone_iff.mpr (r.2.imp_left Eq.symm)
  · exact t.1
  exact t.1

theorem marked_origin (l : c ≤ x) (v : x < (expand s N).values.length) :
    marked (expand s N) (expand s (N+1)) (last s-c) x ↔
    Origin (expand s N) H c x := by
  obtain ⟨j,y,r,m,w,rfl⟩ := d.cover_offset l v
  exact (d.mask m w r).trans (d.origin_mask m w r)

theorem lifted_tail (N : ℕ) :
    LiftTail (expand s N) (expand s (N+1)) c (last s-c) H := by
  have t := d.lt
  refine ⟨by rw [d.hit.width];unfold last at *;omega,d.width_succ N,?_,?_,?_,?_⟩
  · intro x l v
    obtain ⟨j,y,r,m,w,rfl⟩ := d.cover_offset l v
    exact (d.offset m w r).1
  · intro x l v
    obtain ⟨j,y,r,m,w,rfl⟩ := d.cover_offset l v
    have e := (d.offset m w r).2
    split at e
    next q =>
      have u := (d.origin_mask m w r).mp q
      exact .inr ⟨u.1.symm.trans_le (Covers.height u.2),e⟩
    exact .inl e
  · intro x l v i
    obtain ⟨j,y,r,m,w,rfl⟩ := d.cover_offset l v
    rw [Nat.add_sub_of_le t.le,← d.farther m]
    unfold levelAt
    split
    next g => exact d.paired_inside w r ((d.mask m w r).mp g) i
    next g => exact d.paired_outside w r (mt (d.mask m w r).mpr g) i
  intro x y l v q
  rw [d.marked_origin l (q.lt.trans v),d.marked_origin (l.trans q.lt.le) v]
  exact ⟨fun g => g.edge q le_rfl,fun g => g.back q le_rfl⟩

#print axioms lifted_tail
end Hot

end Seed

end OneY.WeakTR
