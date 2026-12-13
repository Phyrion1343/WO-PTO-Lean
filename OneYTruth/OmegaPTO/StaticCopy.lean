import OneYTruth.OmegaPTO.StaticKeys
import OmegaY.Expansion.SupportedDimension
import OmegaY.Expansion.ActualFillCopiedKey
import OmegaY.Expansion.ActualMarkerTransport

/-! A marker's actual cap is bounded by the height of the deleted
top node. This gives a bound on its exponent even when no higher
marker is present. Consequently lift preserves the top coefficient. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion

variable {front : List Nat} {last K : Nat} {p : Preparation front last}
  {result : Mountain}

theorem cap_degree (hLast : 1 < last) (s : MountainKeyDimension p.initial K)
    {a : Row} {d : Nat} (h : Row.bump a d ≤ p.lastTop.row) : d ≤ K := by
  obtain ⟨g⟩ := p.root_geometry hLast
  have top : Row.jump 0 p.lastTop.row ≤ K+1 := by
    apply Row.jump_le_iff.mpr
    intro i hi
    have z := s g.topNode _ (show K < i from hi)
    rw [Frame.height,g.top_cell] at z
    rw [Row.coeff_zero,z]
  by_contra! x
  have bad := Row.coeff_zero_above_bound h (top.trans (show K+1 ≤ d from x))
  rw [Row.coeff_bump_at] at bad
  omega

theorem marker_jump (hLast : 1 < last) (s : MountainKeyDimension p.initial K)
    {block : Nat} {start ambient : Mountain} {references : List Ref} {next : Nat}
    (st : DynamicBlockState p block start references next ambient)
    (d : ColumnCopyData ambient p.marked references next
      (block * (p.reduced.size - 1 - p.root.column)) p.root.column)
    (hNext : next < p.reduced.size) {m : Ref} (hm : m ∈ d.bucket) :
    Row.jump (d.marker_data m hm).current.row (d.marker_data m hm).targetCell.row ≤ K := by
  let md := d.marker_data m hm
  rcases eq_or_lt_of_le md.target_lower with eq|lt
  · change Row.jump md.current.row md.targetCell.row ≤ K
    rw [eq,Row.jump_self]
    exact Nat.zero_le _
  have read : p.reduced[next]? = some d.sources :=
    (st.base_ambient next hNext).symm.trans d.source_column
  have atMarker : Canonical.cellAt p.reduced m = .ok md.current :=
    cellAt_ok_iff.mpr ⟨d.sources,by simpa only [d.marker_columns m hm] using read,md.current_at⟩
  obtain ⟨i,a,he,_⟩ := st.raised_marker_root_interval hLast hm atMarker md.reference lt
  exact (Row.jump_le_of_lt_bump md.target_lower (he ▸ a.target_below)).trans
    (cap_degree hLast s a.cap_top)

theorem effective_band (hLast : 1 < last) (s : MountainKeyDimension p.initial K)
    {block : Nat} {start : Mountain} {references : List Ref}
    {a : (Frame.ofMountain p.reduced).Node}
    (copy : EffectiveCopyOccurrence p block start references a result)
    (node : (Frame.ofMountain result).Node) (h : Frame.ref node = copy.outputRef) :
    Row.coeff ((Frame.ofMountain result).height node) K =
      Row.coeff ((Frame.ofMountain p.reduced).height a) K := by
  have eq : (Frame.ofMountain result).cell node = copy.read.outputCell :=
    Except.ok.inj ((Canonical.cellAt_of_frame_node _ _).symm.trans (h.symm ▸ copy.output_read))
  rw [Frame.height,eq,copy.read.output_row]
  have j := marker_jump hLast s copy.state copy.data a.1.isLt copy.read.marker_mem
  let md := copy.data.marker_data copy.read.marker copy.read.marker_mem
  have low := copy.read.source_lower
  rw [Row.coeff_lift low,← Row.jump_le_iff.mp j K le_rfl]
  change _ = Row.coeff ((Frame.ofMountain p.reduced).cell a).row K
  split_ifs with hj hj
  · exact Row.jump_le_iff.mp hj _ le_rfl
  · have le := Row.coeff_le_of_le_of_jump_le low hj.le
    omega
  · rfl

theorem fill_rows
    {front : List Nat} {last : Nat} {p : Preparation front last} {result : Mountain}
    (edge : RealStoredEdge (Frame.ofMountain result))
    (packet : CopiedNodeOrigin p result edge.upper)
    {marker : Ref} (hm : marker ∈ packet.data.bucket) {gap : List Cell} {original : Cell}
    (hFill : fill packet.before ⟨packet.sourceColumn, marker.index + 1⟩
      (packet.block * (p.reduced.size - 1 - p.root.column))
      (packet.data.marker_data marker hm).current.row
      (packet.data.marker_data marker hm).targetCell.row = .ok gap)
    (hMember : original ∈ gap)
    (hShape : SameShape original ((Frame.ofMountain result).cell edge.upper)) :
    ∃ (reference : (Frame.ofMountain result).Node) (middle : Row),
      Frame.ref reference =
        ⟨(packet.data.marker_data marker hm).sourceParent.column +
          packet.block * (p.reduced.size - 1 - p.root.column),
          (packet.data.marker_data marker hm).targetIndex⟩ ∧
      (Frame.ofMountain result).cell reference = (packet.data.marker_data marker hm).targetCell ∧
      edge.parent.1 = reference.1 ∧
      (packet.data.marker_data marker hm).current.row ≤ (Frame.ofMountain result).height edge.parent ∧
      (Frame.ofMountain result).height edge.parent < middle ∧
      middle ≤ (Frame.ofMountain result).height reference ∧
      (Frame.ofMountain result).height edge.upper ∈
        Row.fillLadder ((Frame.ofMountain result).height edge.parent) middle := by
  let d := packet.data
  let md := d.marker_data marker hm
  let shift := packet.block * (p.reduced.size - 1 - p.root.column)
  have hBefore : PreservesColumns packet.before result :=
    (PreservesColumns.push packet.before packet.column).trans packet.preserved
  obtain ⟨hp, hParentNodes⟩ := Array.getElem?_eq_some_iff.mp md.parent_nodes
  have hParentValid : ColumnValid packet.before (md.sourceParent.column + shift) md.parentNodes :=
    hParentNodes ▸ d.ambient_valid _ hp
  have hStrict := fillRowsStrict_of_columnValid hParentValid
  have hUpperRead : lookup packet.before ⟨packet.sourceColumn, marker.index + 1⟩ = .ok md.upper :=
    lookup_ok_iff.mpr ⟨d.sources, d.source_column, md.upper_at⟩
  have hLeftward := (d.source_valid.stored_valid _ _ _ md.upper_at md.upper_left).1
  have hExact := fill_eq_cells hUpperRead md.upper_left md.parent_nodes hStrict md.target_at
    le_rfl (Nat.add_lt_add_right hLeftward shift) (low := md.current.row)
  have hGap : gap = fillCells md.parentNodes (md.sourceParent.column + shift)
      md.current.row md.targetCell.row := Except.ok.inj (hFill.symm.trans hExact)
  have hActualMember : original ∈ fillCells md.parentNodes (md.sourceParent.column + shift)
      md.current.row md.targetCell.row := hGap ▸ hMember
  obtain ⟨parentIndex, parent, parentUpper, hParent, _, hLow, _, hParentRow, hUpperCap,
    hRung, _, hLeft⟩ := mem_fillCells hStrict md.target_at le_rfl hActualMember
  have hNodesFinal : result[md.sourceParent.column + shift]? = some md.parentNodes :=
    hBefore.column_read md.parent_nodes
  have hParentRead : Canonical.cellAt result ⟨md.sourceParent.column + shift, parentIndex⟩ = .ok parent :=
    cellAt_ok_iff.mpr ⟨md.parentNodes, hNodesFinal, hParent⟩
  have hTargetRead : Canonical.cellAt result ⟨md.sourceParent.column + shift, md.targetIndex⟩ =
      .ok md.targetCell := cellAt_ok_iff.mpr ⟨md.parentNodes, hNodesFinal, md.target_at⟩
  obtain ⟨actualUpper, hActualUpper, hStored⟩ := rawParent_spec edge.parent_eq
  have hUpperEq : actualUpper = edge.upper :=
    Option.some.inj (hActualUpper.symm.trans edge.upper_eq)
  subst actualUpper
  have hParentRef : Frame.ref edge.parent = ⟨md.sourceParent.column + shift, parentIndex⟩ :=
    Option.some.inj (hStored.symm.trans (hShape.2.symm.trans hLeft))
  have hParentRead' : Canonical.cellAt result (Frame.ref edge.parent) = .ok parent := by
    rw [hParentRef]
    exact hParentRead
  have hParentCell : (Frame.ofMountain result).cell edge.parent = parent :=
    Except.ok.inj ((Canonical.cellAt_of_frame_node result edge.parent).symm.trans hParentRead')
  obtain ⟨reference, hReferenceRef, hReferenceCell⟩ := Canonical.frame_node_of_cellAt hTargetRead
  have hColumn : edge.parent.1 = reference.1 := Fin.ext
    ((congrArg Ref.column hParentRef).trans (congrArg Ref.column hReferenceRef).symm)
  refine ⟨reference, parentUpper.row, hReferenceRef, hReferenceCell, hColumn, ?_, ?_, ?_, ?_⟩
  · simpa only [Frame.height,hParentCell] using hLow
  · simpa only [Frame.height, hParentCell] using hParentRow
  · simpa only [Frame.height, hReferenceCell] using hUpperCap
  · change ((Frame.ofMountain result).cell edge.upper).row ∈
      Row.fillLadder ((Frame.ofMountain result).cell edge.parent).row parentUpper.row
    rw [← hShape.1, hParentCell]
    exact hRung

end OmegaY.PTO
#print axioms OmegaY.PTO.effective_band
#print axioms OmegaY.PTO.fill_rows
