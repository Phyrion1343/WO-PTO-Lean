import OneYTruth.OmegaPTO.RowRight

/-! A fixed-row test. A raised marker has a limit cap. No such cap
lies strictly between a row and its immediate successor, so higher
columns reset their lift if the cut is low enough or the successor
already occurs in the root column. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

theorem succ_le_row {a b : Row} (h : a < b) : Row.bump a 0 ≤ b :=
  (Row.bump_mono_exponent _ (Nat.zero_le _)).trans (Row.bump_last_le h)

theorem bump_zero_inj {a b : Row} (h : Row.bump a 0 = Row.bump b 0) : a = b :=
  Row.ext fun i => bump_coeff_same h (Nat.zero_le i)

theorem limit_before {a b : Row} {d : Nat} (l : Row.bump b d ≤ Row.bump a 0) (hd : 0 < d) :
    Row.bump b d ≤ a := by
  by_contra! p
  have eq := le_antisymm l (succ_le_row p)
  exact hd.ne (bump_degree eq.symm)

theorem upper_in_column {F : Frame} {u v : F.Node} (o : F.Ordered)
    (c : u.1 = v.1) (h : F.height u < F.height v) :
    ∃ t, F.upper u = some t ∧ F.height t ≤ F.height v := by
  rcases v with ⟨x,i⟩
  dsimp only at c
  subst x
  have l : u.2.val < i.val := (o.rows_strict _).lt_iff_lt.mp h
  have good : u.2.val+1 < F.length u.1 := by omega
  exact ⟨⟨u.1,⟨u.2.val+1,good⟩⟩,by simp [Frame.upper,good],
    (o.rows_strict _).monotone (show u.2.val+1 ≤ i.val from l)⟩

namespace OneBlock
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {B : Mountain} {w : OneBlock p B}
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}

def Guard (p : Preparation front last) (a : Row) : Prop :=
  p.lastTop.row ≤ Row.bump a 0 ∨
    ∃ v : (Frame.ofMountain p.reduced).Node, v.1.val = p.root.column ∧
      (Frame.ofMountain p.reduced).height v = Row.bump a 0

variable {a : Row}

theorem Guard.bound (h : Guard p a) (c : u.1.val = p.root.column) (l : (F).height u ≤ a)
    {b : Row} (top : b ≤ p.lastTop.row)
    (up : ∀ v, (F).upper u = some v → b ≤ (F).height v) : b ≤ Row.bump a 0 := by
  rcases h with low | ⟨v,cv,eq⟩
  · exact top.trans low
  · have lt := l.trans_lt (Row.lt_bump _ 0)
    obtain ⟨t,ht,le⟩ := upper_in_column (build_normal_of_success p.reduced_build).toOrdered
      (Fin.ext (c.trans cv.symm)) (lt.trans_eq eq.symm)
    exact (up t ht).trans (le.trans eq.le)

theorem root_guard (ru : Real u) (h : Guard p a) (e : (F).height u = a) (t : w.Root u)
    (g : ref z = t.reference) : (G).height z = a := by
  rw [Frame.height,root_cell t g]
  cases t with
  | highTail q => exact q.target_row.trans e
  | selected q =>
    change q.target.row = a
    have lt : q.target.row < Row.bump a 0 := by
      rcases h with top|⟨v,cv,hv⟩
      · exact q.target_below.trans_le (q.cap_top.trans top)
      · have n := build_normal_of_success p.reduced_build
        obtain ⟨y,hy,le⟩ := upper_in_column n.toOrdered
          (Fin.ext (q.source_column.trans cv.symm)) ((e.trans_lt (Row.lt_bump _ 0)).trans_eq hv.symm)
        obtain ⟨b,hb,_⟩ := n.upper_step _ _ ru hy
        exact (w.state.root_endpoint_below_upper w.pos (.selected q) hb hy).trans_le
          (le.trans hv.le)
    exact le_antisymm (le_of_not_gt fun gt => lt.not_ge (succ_le_row gt))
      (e.symm.le.trans q.target_lower)

theorem copy_guard (h : Guard p a) (e : (F).height u = a) (t : w.Copy u)
    (g : ref z = t.outputRef) : (G).height z = a := by
  rw [Frame.height,copy_cell t g,t.read.output_row]
  let md := t.data.marker_data t.read.marker t.read.marker_mem
  have low := t.read.source_lower
  change md.current.row ≤ (F).height u at low
  rcases md.target_lower.eq_or_lt with eq|lt
  · change Row.lift md.current.row md.targetCell.row ((F).height u) = a
    rw [← eq,Row.lift_identity low,e]
  have read : p.reduced[u.1.val]? = some t.data.sources :=
    (t.state.base_ambient _ u.1.isLt).symm.trans t.data.source_column
  have atMarker : Canonical.cellAt p.reduced t.read.marker = .ok md.current :=
    cellAt_ok_iff.mpr ⟨t.data.sources,by
      simpa only [t.data.marker_columns _ t.read.marker_mem] using read,md.current_at⟩
  obtain ⟨i,q,he,pos⟩ := t.state.raised_marker_root_interval w.pos t.read.marker_mem
    atMarker md.reference lt
  have c : q.root.1.val = p.root.column := congrArg Ref.column q.root_ref
  have lim := h.bound c (q.root_row.le.trans (low.trans e.le)) q.cap_top q.root_upper_barrier
  have below : md.targetCell.row < Row.bump md.current.row q.degree :=
    he ▸ q.target_below
  exact (Row.lift_eq_of_ge_cap md.target_lower below
    ((limit_before lim pos).trans e.ge)).trans e

theorem Maps.guard (s : w.Maps u z) (h : Guard p a) (ru : Real u) (e : (F).height u = a) :
    (G).height z = a := by
  cases s with
  | fixed _ g => exact (congrArg Cell.row (fixed_cell w g)).trans e
  | base t g => exact root_guard ru h e t g
  | copied _ t g => exact copy_guard h e t g

end OneBlock
end OmegaY.PTO
#print axioms OmegaY.PTO.OneBlock.Maps.guard

