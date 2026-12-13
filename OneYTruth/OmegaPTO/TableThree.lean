import OneYTruth.OmegaPTO.TableIssue

/-!
# The three physical cuts for a foreign predecessor

The two technical cuts use the original package's row. The first
copy of X receives the lower label's row by ordinary native descent.
That path then freezes under the second cut and under the cut at T.
In all three steps only paths and coordinates actually returned by
RowStep are used. The ability to keep the selected old package and
supply the next helper is a separate transport obligation.
-/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr)

structure Bundle (F : Frame) (U α : Row) (T f X Y : Fin F.width) : Prop where
  next : f.val = T.val+1
  before : f < X
  left : Path F U T X
  right : Path F U T Y
  tag : Path F α X Y

namespace Bundle
variable {front : List Nat} {last : Nat} {A : Mountain} {v : Expr}
  {ha : build (front ++ [last]) = .ok A}
  {U α β : Row} {T f X Y : Fin (Frame.ofMountain A).width}

theorem first (p : Bundle (Frame.ofMountain A) U α T f X Y)
    (h : RowStep v ha α X Y) (lt : β < α)
    (ready : Ready (Frame.ofMountain A) β X) :
    ∃ t x : Fin (Frame.ofMountain h.B).width, t.val = T.val ∧ x.val = X.val ∧
      Path (Frame.ofMountain h.B) U t x ∧ Path (Frame.ofMountain h.B) U t h.j ∧
      Path (Frame.ofMountain h.B) β x h.j := by
  have n := build_normal_of_success ha
  have low := p.tag.descend n ready lt
  obtain ⟨x,hx,e⟩ := h.lower _ _ lt low
  obtain ⟨t,ht,q⟩ := h.atRoot _ _ p.left
  have xl : X.val < front.length := by
    have := e.lt (build_normal_of_success h.run).toOrdered
    rw [← h.boundary,← hx]
    exact this
  obtain ⟨a,b,ea,eb,l⟩ := h.frozen p.left xl
  rw [show a = t from Fin.ext (ea.trans ht.symm),show b = x from Fin.ext (eb.trans hx.symm)] at l
  exact ⟨_,_,ht,hx,l,q,e⟩

theorem second {x : Fin (Frame.ofMountain A).width}
    (h : RowStep v ha α X Y) (toX : Path (Frame.ofMountain A) U T X)
    (toFirst : Path (Frame.ofMountain A) U T x)
    (tag : Path (Frame.ofMountain A) β x X) :
    ∃ t a : Fin (Frame.ofMountain h.B).width, t.val = T.val ∧ a.val = x.val ∧
      Path (Frame.ofMountain h.B) U t a ∧ Path (Frame.ofMountain h.B) U t h.j ∧
      Path (Frame.ofMountain h.B) β a h.j := by
  obtain ⟨a,ha',e⟩ := h.atRoot _ _ tag
  obtain ⟨t,ht,q⟩ := h.atRoot _ _ toX
  have xl : x.val < front.length := by
    rw [← h.boundary,← ha']
    exact e.lt (build_normal_of_success h.run).toOrdered
  obtain ⟨b,c,eb,ec,l⟩ := h.frozen toFirst xl
  rw [show b = t from Fin.ext (eb.trans ht.symm),show c = a from Fin.ext (ec.trans ha'.symm)] at l
  exact ⟨_,_,ht,ha',l,q,e⟩

theorem third {x y : Fin (Frame.ofMountain A).width}
    (p : Bundle (Frame.ofMountain A) U β T f x y)
    (h : RowStep v ha U T X) (before : y.val < front.length) :
    ∃ t g a b : Fin (Frame.ofMountain h.B).width, t.val = T.val ∧ g.val = f.val ∧
      a.val = x.val ∧ b.val = y.val ∧ Bundle (Frame.ofMountain h.B) U β t g a b ∧ b < h.j := by
  have xy := p.tag.lt (build_normal_of_success ha).toOrdered
  obtain ⟨a,b,ea,eb,q⟩ := h.frozen p.tag before
  obtain ⟨t,b',et,eb',r⟩ := h.frozen p.right before
  obtain ⟨t',a',et',ea',l⟩ := h.frozen p.left (lt_trans xy before)
  rw [show t' = t from Fin.ext (et'.trans et.symm),show a' = a from Fin.ext (ea'.trans ea.symm)] at l
  rw [show b' = b from Fin.ext (eb'.trans eb.symm)] at r
  have fx : f.val < a.val := by rw [ea]; exact p.before
  let g : Fin (Frame.ofMountain h.B).width := ⟨f.val,fx.trans a.isLt⟩
  exact ⟨t,g,a,b,et,rfl,ea,eb,⟨p.next.trans (congrArg Nat.succ et.symm),fx,l,r,q⟩,
    show b.val < h.j.val by rw [eb,h.boundary]; exact before⟩

/-- The new head saturates the old head at its own original address,
using the high path to the technical point as the descent source. -/
theorem head_path (p : Bundle (Frame.ofMountain A) U α T f X Y)
    (h : RowStep v ha U T X) {a : Row} {d : Nat} (peak : Peak (Frame.ofMountain A) d T a)
    (low : Row.bump a d < U) :
    ∃ t : Fin (Frame.ofMountain h.B).width, t.val = T.val ∧
      Path (Frame.ofMountain h.B) (Row.bump a d) t h.j := by
  have n := build_normal_of_success ha
  exact h.lower _ _ low (p.left.descend n (peak.occurs.ready n) low)

end Bundle
end OmegaY.PTO
#print axioms OmegaY.PTO.Bundle.first
#print axioms OmegaY.PTO.Bundle.second
#print axioms OmegaY.PTO.Bundle.third
#print axioms OmegaY.PTO.Bundle.head_path

