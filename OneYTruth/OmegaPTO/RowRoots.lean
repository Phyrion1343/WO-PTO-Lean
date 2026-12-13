import OneYTruth.OmegaPTO.RowEffective

/-! Totality for effective positions at the cut column, and behavior
of the immediate successor there. Below the cut the endpoint is a
strict selector. At or above the cut, its actual edge is the graft. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion

namespace OneBlock
variable {front : List Nat} {last : Nat} {p : Preparation front last}
  {B : Mountain} (w : OneBlock p B)
local notation "F" => Frame.ofMountain p.reduced
local notation "G" => Frame.ofMountain B
variable {u v : (Frame.ofMountain p.reduced).Node} {z r : (Frame.ofMountain B).Node}

include w in
theorem high_exists (ru : Real u) (c : u.1.val = p.root.column)
    (l : p.root.index < u.2.val) :
    ∃ t : (F).Node, t.1.val = p.reduced.size - 1 ∧ Real t ∧ (F).height t = (F).height u ∧
      (∀ v, (F).P u = some v → RawRefEdge p.reduced (ref t) (ref v)) ∧
      ((F).P u = none → (F).value t = 1) := by
  have n := build_normal_of_success p.reduced_build
  have high := p.root_node_after_badRoot_is_high w.pos c l
  have one := one_le_height n.toOrdered ru
  have eq := frontierAt_of_height_eq n.toOrdered one (rfl : (F).height u = (F).height u)
  obtain ⟨_,t,ct,rt,_,ht,parents,no⟩ :=
    p.blocks_reduced_root_frontier_correspondence w.pos (no_blocks p) one high c eq
  exact ⟨t,ct,rt,ht high,fun _ f => (parents _ f).2.1,fun e => (no e).2.2⟩

theorem root_exists (ru : Real u) (c : u.1.val = p.root.column) :
    Nonempty (w.Root u) := by
  have n := build_normal_of_success p.reduced_build
  rcases lt_or_ge p.root.index u.2.val with high|low
  · obtain ⟨t,ct,_,ht,_,_⟩ := w.high_exists ru c high
    have read := Canonical.cellAt_of_frame_node p.reduced t
    have read' := (cellAt_eq_of_column_eq (ref := ref t) (w.state.start_preserved _ t.1.isLt)).trans read
    exact ⟨.highTail ⟨_,_,c,p.root_node_after_badRoot_is_high w.pos c high,
      ct,read,read',ht⟩⟩
  · have left := c.trans_lt p.root_before_last
    have read := (build_changed_last_preserves_ref (ref := ref u)
      p.initial_build p.reduced_build left).trans (Canonical.cellAt_of_frame_node p.reduced u)
    obtain ⟨nodes,col,cell⟩ := cellAt_ok_iff.mp read
    have co : p.initial[p.root.column]? = some nodes := by rw [← c]; exact col
    have pos := Row.zero_lt_one.trans_le (one_le_height n.toOrdered ru)
    obtain ⟨a⟩ := w.state.actual_root_interval w.pos co cell low pos
    have id : u = a.root := Executable.ref_injective _
      ((congrArg₂ Ref.mk c rfl).trans a.root_ref.symm)
    obtain ⟨b,_⟩ := w.state.exact_effective_root_reference w.pos a id
    exact ⟨.selected b⟩

theorem total (ru : Real u) (l : u.1.val < front.length) : ∃ z, w.Maps u z := by
  rcases lt_trichotomy u.1.val p.root.column with low|eq|high
  · exact ⟨_,.fixed low (w.preserved.mapNode_ref u)⟩
  · obtain ⟨b⟩ := w.root_exists ru eq
    obtain ⟨t,ht,_⟩ := Canonical.frame_node_of_cellAt b.start_read
    exact ⟨_,.base b ((w.preserved.mapNode_ref t).trans ht)⟩
  · exact w.copy_exists l high

theorem root_at (a : w.Root u) (e : ref z = a.reference) (eq : u.2.val = p.root.index) :
    (G).P z = ((F).P u).map w.preserved.mapNode := by
  obtain ⟨t,ht,_⟩ := Canonical.frame_node_of_cellAt a.start_read
  have g := w.state.highest_root_endpoint_rawParent w.pos (no_blocks p) a eq ht
  have hu : ref u = p.root := congrArg₂ Ref.mk a.source_column eq
  have ru : Real u := by
    obtain ⟨b⟩ := p.root_geometry w.pos
    change 0 < u.2.val
    rw [show u.2.val = b.rootNode.2.val from congrArg Ref.index (hu.trans b.root_ref.symm)]
    exact b.root_real
  have rz := (Maps.base a e).real ru
  have ez : z = w.preserved.mapNode t := Executable.ref_injective _
    (e.trans ((w.preserved.mapNode_ref t).trans ht).symm)
  have rt : Real t := by
    change 0 < t.2.val
    rw [← w.preserved.mapNode_index t,← ez]
    exact rz
  have n := build_normal_of_success p.reduced_build
  rw [n.rawParent_eq_P rt] at g
  cases h : (F).P u with
  | some v =>
    rw [h,Option.map_some] at g
    have edge := (RawRefEdge.of_rawParent ((n.rawParent_eq_P rt).trans g)).preserve w.preserved
    rw [Option.map_some,← w.normal.rawParent_eq_P rz]
    exact edge.rawParent (e.trans ht.symm) ((w.preserved.mapNode_ref v).trans
      (w.state.base_preserved.mapNode_ref v).symm)
  | none =>
    rw [h,Option.map_none] at g
    have val : (F).value t = 1 := by
      have pos := n.real_positive t rt
      by_contra! h'
      obtain ⟨v,b⟩ := n.parent_exists (u := t) (by omega)
      rw [g] at b
      contradiction
    have val' : (G).value z = 1 := by
      rw [ez,Frame.value,w.preserved.mapNode_cell]
      exact val
    rw [Option.map_none]
    cases f : (G).P z with
    | none => rfl
    | some q => have := P_value w.normal.toOrdered f; omega

theorem root_high (a : w.Root u) (e : ref z = a.reference) (ru : Real u)
    (l : p.root.index < u.2.val) :
    (G).P z = ((F).P u).map w.preserved.mapNode := by
  obtain ⟨t,ct,rt,ht,pr,no⟩ := w.high_exists ru a.source_column l
  have h : (G).height z = (F).height u := by
    rw [show (G).height z = a.target.row from congrArg Cell.row (root_cell a e)]
    have high := p.root_node_after_badRoot_is_high w.pos a.source_column l
    cases a with
    | selected r => exact (not_lt_of_ge high r.source_below_lastTop).elim
    | highTail r => exact r.target_row
  have rz := (Maps.base a e).real ru
  have id : z = w.preserved.mapNode t := node_eq_of_column_height w.normal.toOrdered
    (Fin.ext (((congrArg Ref.column e).trans a.reference_column).trans
      ((w.preserved.mapNode_column t).trans ct).symm))
    (h.trans ((w.preserved.mapNode_height t).trans ht).symm)
  cases f : (F).P u with
  | some v =>
    rw [Option.map_some,← w.normal.rawParent_eq_P rz,id]
    exact ((pr v f).preserve w.preserved).rawParent
      (w.preserved.mapNode_ref t) (w.preserved.mapNode_ref v)
  | none =>
    have val : (G).value z = 1 := by
      rw [id,Frame.value,w.preserved.mapNode_cell]
      exact no f
    rw [Option.map_none]
    cases f : (G).P z with
    | none => rfl
    | some q => have := P_value w.normal.toOrdered f; omega

end OneBlock
end OmegaY.PTO
#print axioms OmegaY.PTO.OneBlock.total

