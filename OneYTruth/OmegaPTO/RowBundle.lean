import OneYTruth.OmegaPTO.RowAxis
import OneYTruth.OmegaPTO.TableThree

/-! Both upper and technical paths of an old private package on the
right branch of an actual one-copy payment, plus the low paths across
the seam. A cut may be at the head or a private field, but never at
the immediate follower. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

namespace RowStep
variable {front : List Nat} {last K : Nat} {A : Mountain} {s : Dynamics.Expr}
  {ha : build (front ++ [last]) = .ok A} {β : Row}
  {c m : Fin (Frame.ofMountain A).width} (r : RowStep s ha β c m)
local notation "F" => Frame.ofMountain A
local notation "H" => Frame.ofMountain r.prep.reduced
local notation "G" => Frame.ofMountain r.B
variable {x y : Fin (Frame.ofMountain A).width} {a b : Row} {d : Nat}

theorem right_adjacent (l : y.val < front.length) (next : y.val = x.val+1) (ne : y ≠ c) :
    (r.rightCol y).val = (r.rightCol x).val+1 := by
  rw [r.col_val l,r.col_val (show x.val < front.length by omega)]
  have diff : y.val ≠ c.val := fun e => ne (Fin.ext e)
  unfold old
  split_ifs <;> omega

theorem right_bundle {T f X Y : Fin (F).width} {high : Row}
    (q : Bundle F (Row.bump high 0) (Row.bump a 0) T f X Y)
    (price : Technical F x a) (tag : Path F (Row.bump a 0) x X)
    (l : Y.val < front.length) (ne : f ≠ c) (cap : β ≤ Row.bump high 0) :
    Bundle G (Row.bump high 0) (Row.bump (r.rightRow x a) 0)
      (r.rightCol T) (r.rightCol f) (r.rightCol X) (r.rightCol Y) := by
  have n := build_normal_of_success ha
  have lx : X.val < front.length := lt_trans (q.tag.lt n.toOrdered) l
  exact ⟨r.right_adjacent (lt_trans q.before lx) q.next ne,r.right_mono q.before lx,
    r.stable_path (.inl cap) lx q.left,r.stable_path (.inl cap) l q.right,
    r.technical_extra price l tag q.tag⟩

theorem bundle_frozen_price {T f X Y : Fin (F).width} {high : Row}
    (q : Bundle F (Row.bump high 0) (Row.bump a 0) T f X Y)
    (price : Technical F x a) (tag : Path F (Row.bump a 0) x X)
    (l : Y.val < front.length) (ne : f ≠ c) (cap : β ≤ Row.bump high 0)
    (lt : x < c) :
    Bundle G (Row.bump high 0) (Row.bump a 0)
      (r.rightCol T) (r.rightCol f) (r.rightCol X) (r.rightCol Y) := by
  have g := r.right_bundle q price tag l ne cap
  rwa [r.fixed lt price.last.occurs] at g

theorem across {z : Fin (G).width} (ez : z.val = x.val)
    (p : Path F a x m) (lt : a < β)
    (q : c = y ∨ Path F a c y)
    (move : Path F a c y → Path G a (r.rightCol c) (r.rightCol y)) :
    Path G a z (r.rightCol y) := by
  obtain ⟨u,e,h⟩ := r.lower _ _ lt p
  have id : z = u := Fin.ext (ez.trans e.symm)
  rw [id]
  rcases q with e|g
  · rw [← e,r.mapped_cut]; exact h
  · exact h.trans (r.mapped_cut ▸ move g)

theorem cross_short {z : Fin (G).width} (ez : z.val = x.val)
    (cut : Occurs F c (Row.bump (Row.bump 1 0) 0)) (l : y.val < front.length)
    (p : Path F (Row.bump (Row.bump 1 0) 0) x m) (lt : Row.bump (Row.bump 1 0) 0 < β)
    (q : c = y ∨ Path F (Row.bump (Row.bump 1 0) 0) c y) :
    Path G (Row.bump 1 0) z (r.rightCol y) ∧
      Path G (Row.bump (Row.bump 1 0) 0) z (r.rightCol y) := by
  have g := r.across ez p lt q (r.stable_path (.inr cut) l)
  exact ⟨g.at_bottom (build_normal_of_success r.run),g⟩

theorem cross_technical {z : Fin (G).width} (ez : z.val = x.val)
    (l : y.val < front.length) (p : Path F (Row.bump a 0) x m) (lt : Row.bump a 0 < β)
    (q : c = y ∨ Path F (Row.bump a 0) c y)
    (price : Technical F x a) (xc : x < c) (anchor : Path F (Row.bump a 0) x c) :
    Path G (Row.bump a 0) z (r.rightCol y) := by
  apply r.across ez p lt q
  intro path
  have g := r.technical_extra price l anchor path
  rwa [r.fixed xc price.last.occurs] at g

end RowStep
end OmegaY.PTO
#print axioms OmegaY.PTO.RowStep.right_bundle
#print axioms OmegaY.PTO.RowStep.cross_short
#print axioms OmegaY.PTO.RowStep.cross_technical

