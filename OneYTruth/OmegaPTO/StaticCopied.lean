import OneYTruth.OmegaPTO.StaticCopy

/-! Complete transport for copied columns. The native certificate at
dimension K−1 controls the tail. When K=0 there is no tail to compare
and the nonempty fill alternative is impossible. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion

variable {front : List Nat} {last K : Nat} {p : Preparation front last}
  {result : Mountain} {copies : Nat}

def CopyBound (p : Preparation front last) (result : Mountain)
    (h : (Frame.ofMountain result).Ordered) (e : RealStoredEdge (Frame.ofMountain result))
    (K : Nat) :=
  ∃ b : ActualCopiedKeyBound p result h e (K-1), band K e = band K b.source

theorem effective_bound (hLast : 1 < last) (s : MountainKeyDimension p.initial K)
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (edge : RealStoredEdge (Frame.ofMountain result))
    (packet : CopiedNodeOrigin p result edge.upper)
    (source : RealStoredEdge (Frame.ofMountain p.reduced))
    (copy : EffectiveCopyOccurrence p packet.block packet.start packet.references source.lower
      (packet.before.push packet.column))
    (hSourceColumn : source.lower.1.val = packet.sourceColumn)
    (hLower : Frame.ref edge.lower = (copy.extend packet.preserved).outputRef) :
    CopyBound p result
      (expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun).toOrdered edge K := by
  have hBefore : source.lower.1.val < packet.sourceColumn + 1 := by omega
  obtain ⟨hParentColumn, hChildColumn⟩ := packet.after_state.preserved_effective_edge_columns
    packet.after_history hLast packet.start_run source hBefore copy packet.preserved edge hLower
  exact ⟨{
    block := packet.block
    block_pos := packet.block_pos
    source := source
    source_right := by rw [hSourceColumn]; exact packet.source_right
    parent_column := hParentColumn
    child_column := hChildColumn
    key_le := packet.after_state.preserved_effective_edge_nat_key_le
      packet.after_history hLast packet.start_run source hBefore copy packet.preserved hRun edge hLower
        (K-1) },effective_band hLast s (copy.extend packet.preserved) edge.lower hLower⟩

private theorem index_lt {F : Frame} (hF : F.Ordered)
    {a b : F.Node} (hc : a.1 = b.1) (hh : F.height a < F.height b) :
    a.2.val < b.2.val := by
  rcases a with ⟨c,i⟩
  rcases b with ⟨d,j⟩
  dsimp only at hc
  subst d
  exact (hF.rows_strict c).lt_iff_lt.mp hh

theorem fill_bound (hLast : 1 < last) (s : MountainKeyDimension p.initial K)
    (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (edge : RealStoredEdge (Frame.ofMountain result))
    (packet : CopiedNodeOrigin p result edge.upper)
    (hFillOrigin : FillUpperOrigin packet.data ((Frame.ofMountain result).cell edge.upper)) :
    CopyBound p result
      (expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun).toOrdered edge K := by
  let F := Frame.ofMountain result
  have hLegal := build_success_legal p.initial_build
  have hNormal := expandDiagram_normal hLegal hRun
  have hSupport := expandDiagram_key_dimension p.initial_build s hRun
  let hOrdered := (expandDiagram_valid_of_success hLegal hRun).toOrdered
  obtain ⟨marker, hm, gap, original, hFill, hMember, hShape⟩ := hFillOrigin
  obtain ⟨control, hControlColumn, hControlParentRef, _, hControlRow, _, hDegree⟩ :=
    packet.reference_gap_control_edge hLast hm hFill hMember
  obtain ⟨reference, middle, hReferenceRef, cell, hParentColumn, low, gapLt, high, rung⟩ :=
    fill_rows edge packet hm hFill hMember hShape
  have hParentEq : control.parent = reference := Executable.ref_injective _
    (hControlParentRef.trans hReferenceRef.symm)
  have refJump := marker_jump hLast s packet.state packet.data packet.source_bound hm
  have refRow := congrArg Cell.row cell
  change F.height reference = _ at refRow
  have j : Row.jump (F.height edge.parent) (F.height reference) ≤ K := by
    apply (Row.jump_le_between low (gapLt.le.trans high) _).2
    rw [refRow]
    exact refJump
  have same : band K edge = band K control := by
    rw [band_parent hNormal.rawRowGeometry hSupport edge,
      band_parent hNormal.rawRowGeometry hSupport control,hParentEq]
    exact Row.jump_le_iff.mp j _ le_rfl
  have deg := edge.degree_lt_reference_jump_of_ladder hNormal.rawRowGeometry gapLt high rung
  have kp : 0 < K := lt_of_le_of_lt (Nat.zero_le _) (deg.trans_le j)
  have hP : F.P edge.lower = some edge.parent :=
    (hNormal.rawParent_eq_P edge.lower_real).symm.trans edge.parent_eq
  have hReal := real_of_value_pos hOrdered (P_value hOrdered hP).1
  have idx := index_lt hOrdered hParentColumn (gapLt.trans_le high)
  have v := vertical hNormal hReal hParentColumn idx
    (show Row.jump (F.height edge.parent) (F.height reference) ≤ (K-1)+1 by omega)
    edge.degree deg
  let labels : Fin F.width → Nat := fun c => c.val
  have key : Keys.eval (edge.keyTemplate hOrdered (K-1)) labels <
      Keys.eval (control.keyTemplate hOrdered (K-1)) labels := by
    rw [edge.eval_keyTemplate_eq_truncate hOrdered (show edge.degree ≤ K-1 from Nat.le_sub_one_of_lt (deg.trans_le j)),
        control.eval_keyTemplate_eq_truncate hOrdered (show control.degree ≤ K-1 by omega),
        hParentEq]
    exact rootPrefix_lt_arbitrary_truncate hOrdered labels (fun _ _ h => h) v _
  have hChild : control.lower.1 = edge.lower.1 :=
    hControlColumn.trans (upper_spec edge.upper_eq).1
  have hParent : control.parent.1 = edge.parent.1 :=
    (congrArg Sigma.fst hParentEq).trans hParentColumn.symm
  have hUpperColumn : control.upper.1 = edge.upper.1 :=
    (upper_spec control.upper_eq).1.trans hControlColumn
  let controlPacket := packet.retarget control.upper hUpperColumn
  have hControlAt : packet.column[control.lower.2.val]? =
      some ((Frame.ofMountain result).cell control.lower) :=
    packet.read_same_column control.lower hControlColumn
  obtain ⟨certificate⟩ := packet.data.marker_effective_adjacent_source packet.copy_run
    hControlAt hm hControlRow
  obtain ⟨source, copy, hSourceColumn, hLowerRef⟩ := controlPacket.effective_adjacent_source
    control hOrdered certificate
  obtain ⟨bound,e⟩ := effective_bound hLast s hRun control controlPacket source copy hSourceColumn hLowerRef
  exact ⟨bound.weaken (congrArg Fin.val hParent.symm) (congrArg Fin.val hChild.symm) key.le,
    same.trans e⟩

theorem copied (hLast : 1 < last) (s : MountainKeyDimension p.initial K)
    (hCopies : 0 < copies) (hRun : expandDiagram (front ++ [last]) copies = .ok result)
    (edge : RealStoredEdge (Frame.ofMountain result))
    (hColumn : p.reduced.size ≤ edge.lower.1.val) :
    CopyBound p result
      (expandDiagram_valid_of_success (build_success_legal p.initial_build) hRun).toOrdered edge K := by
  rcases p.copied_edge_source_or_fill hLast hCopies hRun edge hColumn with
    ⟨packet, source, copy, hSourceColumn, hLower⟩ | ⟨packet, hFill⟩
  · exact effective_bound hLast s hRun edge packet source copy hSourceColumn hLower
  · exact fill_bound hLast s hRun edge packet hFill

end OmegaY.PTO

#print axioms OmegaY.PTO.copied
