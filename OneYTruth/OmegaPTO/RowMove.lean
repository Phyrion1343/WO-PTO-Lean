import OneYTruth.OmegaPTO.RowNode

/-! Transport a whole fixed-row numerical path on the right branch.
The transported row is computed from either effective lower endpoint. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

theorem Ready.eq_bump {F : Frame} {u : F.Node} {x : Fin F.width} {a : Row} {d : Nat}
    (h : Ready F (Row.bump a d) x) (o : F.Ordered) (c : u.1 = x)
    (b : Below F (Row.bump a d) u) :
    Row.bump (F.height u) d = Row.bump a d := by
  obtain ⟨v,cv,bv,e,eq⟩ := h
  have id := b.unique bv o (cv.trans c.symm)
  subst v
  rw [← bump_degree eq] at eq; exact eq.symm

namespace OneBlock
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {B : Mountain} {w : OneBlock p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}

theorem Maps.valid (s : w.Maps u z) : u.1.val < front.length := by
  have l : z.1.val < B.size := z.1.isLt
  rw [s.address,w.size] at l
  have lt := p.root_before_last
  unfold old at l
  split at l <;> omega

theorem Maps.leg (s : w.Maps u z) (t : w.Maps v r) (rp : w.RootPaths)
    {a : Row} {d : Nat} (hp : (F).P u = some v) (row : (F).aboveHeight u = Row.bump a d) :
    Row.bump ((G).height r) d = Row.bump ((G).height z) d ∧
    Path G (Row.bump ((G).height r) d) r.1 z.1 := by
  have n := build_normal_of_success p.reduced_build
  have degree := (segment_of_parent n hp row).jump_eq
  rcases lt_or_ge p.root.column u.1.val with right|left
  · obtain ⟨q,t',f,j⟩ := s.edge right hp
    have e := t.unique t'
    subst q
    have eq := Row.bump_eq_of_jump_le (j.trans degree).le
    refine ⟨eq.symm,.one ⟨z,r,rfl,rfl,f,?_⟩⟩
    rw [w.normal.above_row f,Row.B,j,degree,eq]
  · have less : v.1.val < p.root.column := lt_of_lt_of_le (P_column_lt n.toOrdered hp) left
    have id := t.unique (.fixed less (w.preserved.mapNode_ref v))
    have col : r.1.val = v.1.val := by rw [id,w.preserved.mapNode_column]
    have eq : Row.bump ((G).height r) d = Row.bump a d := by
      rw [id,w.preserved.mapNode_height,← row,n.above_row hp,Row.B,← degree]
      exact (Row.bump_eq_of_jump_le le_rfl).symm
    rw [eq]
    have path : Path F (Row.bump a d) v.1 u.1 := .one ⟨u,v,rfl,rfl,hp,row⟩
    cases s with
    | fixed low e =>
      have sh : Shared p.reduced B p.reduced.size := fun _ l => (w.preserved _ l).symm
      obtain ⟨i,j,ci,cj,h⟩ := sh.path n w.normal path u.1.isLt
      have col' : z.1.val = u.1.val := congrArg Ref.column e
      refine ⟨?_,?_⟩
      · rw [show (G).height z = (F).height u from congrArg Cell.row (fixed_cell w e),
          ← row,n.above_row hp,Row.B,degree]
      · rwa [Fin.ext (col.trans ci.symm),Fin.ext (col'.trans cj.symm)]
    | base b e =>
      obtain ⟨i,j,ci,cj,h⟩ := rp b.source_column path
      have col' := (Maps.base b e).address
      rw [b.source_column,old_cut p.root_before_last] at col'
      refine ⟨?_,?_⟩
      · rw [← degree,root_bump b e hp,row,degree]
      · rwa [Fin.ext (col.trans ci.symm),Fin.ext (col'.trans cj.symm)]
    | copied l _ _ => exact (not_lt_of_ge left l).elim

theorem Maps.path (s : w.Maps u z) (t : w.Maps v r) (rp : w.RootPaths)
    {a : Row} {d : Nat} {x y : Fin (F).width}
    (h : Path F (Row.bump a d) x y)
    (cu : u.1 = x) (cv : v.1 = y)
    (bu : Below F (Row.bump a d) u) (bv : Below F (Row.bump a d) v) :
    Row.bump ((G).height z) d = Row.bump ((G).height r) d ∧
    Path G (Row.bump ((G).height z) d) z.1 r.1 := by
  have n := build_normal_of_success p.reduced_build
  induction h generalizing v r with
  | one edge =>
    obtain ⟨q,b,cb,cq,f,row⟩ := edge
    obtain ⟨bq,bb⟩ := parent_below n f row
    have eq := bv.unique bq n.toOrdered (cq.trans cv.symm)
    have eb := bu.unique bb n.toOrdered (cb.trans cu.symm)
    subst q b
    exact t.leg s rp f row
  | step prev edge ih =>
    obtain ⟨q,b,cb,cq,f,row⟩ := edge
    obtain ⟨bq,bb⟩ := parent_below n f row
    have eq := bv.unique bq n.toOrdered (cq.trans cv.symm)
    subst q
    obtain ⟨m,tm⟩ := w.total bb.real (lt_trans (P_column_lt n.toOrdered f) t.valid)
    obtain ⟨e,l⟩ := ih tm cb bb
    obtain ⟨g,k⟩ := t.leg tm rp f row
    exact ⟨e.trans g,l.trans (e.symm ▸ k)⟩

theorem Maps.relay (s : w.Maps u z) (rp : w.RootPaths) {d : Nat} {y : Fin (F).width}
    (bu : Below F (Row.bump ((F).height u) d) u)
    (h : Path F (Row.bump ((F).height u) d) u.1 y) (l : y.val < front.length) :
    ∃ v r, w.Maps v r ∧ v.1 = y ∧ Below F (Row.bump ((F).height u) d) v ∧
      Row.bump ((G).height z) d = Row.bump ((G).height r) d ∧
      Path G (Row.bump ((G).height z) d) z.1 r.1 := by
  obtain ⟨v,c,b,_⟩ := (h.ready (build_normal_of_success p.reduced_build)).2
  obtain ⟨r,t⟩ := w.total b.real (by rw [c]; exact l)
  exact ⟨v,r,t,c,b,s.path t rp h rfl c bu b⟩

end OneBlock
end OmegaY.PTO
#print axioms OmegaY.PTO.OneBlock.Maps.path

