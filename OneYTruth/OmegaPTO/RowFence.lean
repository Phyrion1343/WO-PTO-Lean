import OneYTruth.OmegaPTO.RowTracks

/-! A general open barrier at the root. Below the barrier, raised
markers stay below it. We will use this with the first infinite row
to compare technical prices after finite or higher payments. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

namespace OneBlock
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {B : Mountain} {w : OneBlock p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}

def Fence (p : Preparation front last) (b : Row) : Prop :=
  p.lastTop.row ≤ b ∨
    ∃ v : (Frame.ofMountain p.reduced).Node, v.1.val = p.root.column ∧
      (Frame.ofMountain p.reduced).height v = b

variable {b : Row}

theorem Fence.bound (h : Fence p b) (c : u.1.val = p.root.column) (l : (F).height u < b)
    {a : Row} (top : a ≤ p.lastTop.row)
    (up : ∀ v, (F).upper u = some v → a ≤ (F).height v) : a ≤ b := by
  rcases h with low | ⟨v,cv,eq⟩
  · exact top.trans low
  · obtain ⟨t,ht,le⟩ := upper_in_column (build_normal_of_success p.reduced_build).toOrdered
      (Fin.ext (c.trans cv.symm)) (l.trans_eq eq.symm)
    exact (up t ht).trans (le.trans eq.le)

theorem root_fence (ru : Real u) (h : Fence p b) (e : (F).height u < b) (t : w.Root u)
    (g : ref z = t.reference) : (G).height z < b := by
  rw [Frame.height,root_cell t g]
  cases t with
  | highTail q => exact q.target_row.trans_lt e
  | selected q =>
    change q.target.row < b
    rcases h with top|⟨v,cv,hv⟩
    · exact q.target_below.trans_le (q.cap_top.trans top)
    · have n := build_normal_of_success p.reduced_build
      obtain ⟨y,hy,le⟩ := upper_in_column n.toOrdered
        (Fin.ext (q.source_column.trans cv.symm)) (e.trans_eq hv.symm)
      obtain ⟨a,ha,_⟩ := n.upper_step _ _ ru hy
      exact (w.state.root_endpoint_below_upper w.pos (.selected q) ha hy).trans_le (le.trans hv.le)

theorem copy_fence (h : Fence p b) (e : (F).height u < b) (t : w.Copy u)
    (g : ref z = t.outputRef) : (G).height z < b := by
  rw [Frame.height,copy_cell t g,t.read.output_row]
  let md := t.data.marker_data t.read.marker t.read.marker_mem
  have low := t.read.source_lower
  change md.current.row ≤ (F).height u at low
  rcases md.target_lower.eq_or_lt with eq|lt
  · change Row.lift md.current.row md.targetCell.row ((F).height u) < b
    rw [← eq,Row.lift_identity low]
    exact e
  have read : p.reduced[u.1.val]? = some t.data.sources :=
    (t.state.base_ambient _ u.1.isLt).symm.trans t.data.source_column
  have atMarker : Canonical.cellAt p.reduced t.read.marker = .ok md.current :=
    cellAt_ok_iff.mpr ⟨t.data.sources,by
      simpa only [t.data.marker_columns _ t.read.marker_mem] using read,md.current_at⟩
  obtain ⟨i,q,he,_⟩ := t.state.raised_marker_root_interval w.pos t.read.marker_mem
    atMarker md.reference lt
  have c : q.root.1.val = p.root.column := congrArg Ref.column q.root_ref
  have lim := h.bound c (q.root_row.trans_lt (lt_of_le_of_lt low e)) q.cap_top q.root_upper_barrier
  have below : md.targetCell.row < Row.bump md.current.row q.degree :=
    he ▸ q.target_below
  rcases lt_or_ge ((F).height u) (Row.bump md.current.row q.degree) with lo|hi
  · exact (Row.lift_mem_interval md.target_lower below low lo).2.trans_le lim
  · exact (Row.lift_eq_of_ge_cap md.target_lower below hi).trans_lt e

theorem Maps.fence (s : w.Maps u z) (h : Fence p b) (ru : Real u) (e : (F).height u < b) :
    (G).height z < b := by
  cases s with
  | fixed _ g => exact (congrArg Cell.row (fixed_cell w g)).trans_lt e
  | base t g => exact root_fence ru h e t g
  | copied _ t g => exact copy_fence h e t g

end OneBlock
end OmegaY.PTO
#print axioms OmegaY.PTO.OneBlock.Maps.fence

