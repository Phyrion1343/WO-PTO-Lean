import OneYTruth.OmegaPTO.StaticCopied
import OmegaY.Expansion.BoundaryKeyClassification

/-! The actual boundary classification at residual dimension D−1.
The band equality is obtained independently from the fixed parent cell.
At D=0 the auxiliary coordinate at index 0 will be ignored. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion

structure StaticBoundary {front : List Nat} {last : Nat}
    (p : Preparation front last) (hLast : 1 < last) (block : Nat)
    (edge : RealStoredEdge (Frame.ofMountain (p.spliceMountain hLast (block + 1))))
    (D : Nat) where
  source : RealStoredEdge (Frame.ofMountain p.reduced)
  same : band D edge = band D source
  source_last : source.lower.1.val = front.length
  parent_column : edge.parent.1.val = copiedKeyColumn p.root.column
    (block * (front.length - p.root.column)) source.parent.1.val
  key_le : Keys.eval (edge.keyTemplate (p.spliceMountain_valid hLast (block + 1)).toOrdered (D-1))
      (fun c => c.val) ≤
    Keys.eval (source.keyTemplate p.reduced_valid.toOrdered (D-1))
      (fun c => copiedKeyColumn p.root.column (block * (front.length - p.root.column)) c.val)

theorem splice_boundary_bound
    {front : List Nat} {last : Nat} (p : Preparation front last) (hLast : 1 < last)
    (block : Nat)
    (edge : RealStoredEdge (Frame.ofMountain (p.spliceMountain hLast (block + 1))))
    (hColumn : edge.lower.1.val = (p.spliceMountain hLast block).size)
    (D : Nat) (hDimension : MountainKeyDimension p.initial D) :
    Nonempty (StaticBoundary p hLast block edge D) := by
  have hPhysicalColumn : edge.lower.1.val =
      front.length + block * (front.length - p.root.column) := by
    rw [hColumn, p.spliceMountain_size]
    rfl
  by_cases hZero : block = 0
  · subst block
    have hPreserved : PreservesColumns p.reduced (p.spliceMountain hLast 1) := by
      simpa only [p.physicalBlock_zero] using p.physicalBlock_preserved_next_graph hLast 0
    have hSourceBound : edge.lower.1.val < p.reduced.size := by
      rw [p.reduced_size_eq]
      omega
    obtain ⟨source, hEdge⟩ := hPreserved.storedEdge_preimage
      (p.spliceMountain_valid hLast 1).toOrdered edge hSourceBound
    have hMapped := congrArg (fun e => e.lower.1.val) hEdge
    have hSource : source.lower.1.val = front.length := by
      have hSame : (hPreserved.storedEdge source).lower.1.val = source.lower.1.val :=
        hPreserved.mapNode_column source.lower
      rw [hSame] at hMapped
      omega
    have hParent : edge.parent.1.val = source.parent.1.val := by
      rw [← hEdge]
      exact hPreserved.mapNode_column source.parent
    have hEval := hPreserved.storedEdge_key_eval (Label := Nat)
      p.reduced_valid.toOrdered (p.spliceMountain_valid hLast 1).toOrdered source (D-1)
      (fun c => c.val)
    rw [hEdge] at hEval
    change Keys.eval (edge.keyTemplate (p.spliceMountain_valid hLast 1).toOrdered (D-1))
        (fun c => c.val) = Keys.eval (source.keyTemplate p.reduced_valid.toOrdered (D-1))
        (fun c => c.val) at hEval
    refine ⟨⟨source, ?_, hSource, ?_, ?_⟩⟩
    · rw [← hEdge]
      simp only [band,PreservesColumns.storedEdge,hPreserved.mapNode_height]
    · simpa only [Nat.zero_mul, copiedKeyColumn, Nat.add_zero, ite_self] using hParent
    · simpa only [Nat.zero_mul, copiedKeyColumn, Nat.add_zero, ite_self] using hEval.le
  · have hCopied : p.reduced.size ≤ edge.lower.1.val := by
      rw [p.reduced_size_eq]
      have hWidth : 0 < front.length - p.root.column := Nat.sub_pos_of_lt p.root_before_last
      have hProduct : 0 < block * (front.length - p.root.column) :=
        Nat.mul_pos (Nat.pos_of_ne_zero hZero) hWidth
      omega
    obtain ⟨bound,same⟩ := copied hLast hDimension (by omega : 0 < block + 1)
      (p.expandDiagram_eq_spliceMountain_all hLast (block + 1)) edge hCopied
    obtain ⟨hBlock, hSource⟩ := bound.boundary_coordinates hPhysicalColumn
    refine ⟨⟨bound.source, same, hSource, ?_, ?_⟩⟩
    · simpa only [hBlock, p.reduced_block_width] using bound.parent_column
    · simpa only [hBlock, p.reduced_block_width] using bound.key_le

theorem decrement_band
    {front : List Nat} {last D : Nat} {p : Preparation front last}
    (hLast : 1 < last) (s : MountainKeyDimension p.initial D)
    (old : RealStoredEdge (Frame.ofMountain p.initial))
    (source : RealStoredEdge (Frame.ofMountain p.reduced))
    (hParent : Frame.ref old.parent = Frame.ref source.parent)
    (hColumn : source.lower.1.val = front.length) :
    band D source = band D old := by
  rw [band_parent (build_normal_of_success p.initial_build).rawRowGeometry s old,
    band_parent (build_normal_of_success p.reduced_build).rawRowGeometry
      (p.reduced_key_dimension hLast s) source]
  have before : (Frame.ref source.parent).column < front.length :=
    (rawParent_column_lt p.reduced_valid.toOrdered source.parent_eq).trans_eq hColumn
  have cell := build_changed_last_preserves_ref p.initial_build p.reduced_build before
  rw [cellAt_of_frame_node, ← hParent,cellAt_of_frame_node] at cell
  exact congrArg (fun c : Cell => Row.coeff c.row D) (Except.ok.inj cell).symm

inductive BoundaryOrigin {front : List Nat} {last : Nat}
    (p : Preparation front last) (g : RootGeometry p) (hLast : 1 < last) (block : Nat)
    (edge : RealStoredEdge (Frame.ofMountain (p.spliceMountain hLast (block + 1))))
    (D : Nat) : Prop
  | lower (old : g.LowerEdge)
      (hBand : band D edge = band D old.val)
      (hParent : edge.parent.1.val = copiedKeyColumn p.root.column
        (block * (front.length - p.root.column)) old.val.parent.1.val)
      (hKey : Keys.eval (edge.keyTemplate (p.spliceMountain_valid hLast (block + 1)).toOrdered (D-1))
          (fun c => c.val) ≤
        Keys.eval (old.val.keyTemplate p.initial_valid.toOrdered (D-1))
          (fun c => copiedKeyColumn p.root.column (block * (front.length - p.root.column)) c.val))
  | grafted (old : RealStoredEdge (Frame.ofMountain p.initial.pop))
      (hBand : band D edge = band D old)
      (hColumn : old.lower.1.val = p.root.column)
      (hParent : edge.parent.1.val = old.parent.1.val)
      (hKey : Keys.eval (edge.keyTemplate (p.spliceMountain_valid hLast (block + 1)).toOrdered (D-1))
          (fun c => c.val) ≤
        Keys.eval (old.keyTemplate p.initial_valid.pop.toOrdered (D-1))
          (fun c => copiedKeyColumn p.root.column ((block + 1) * (front.length - p.root.column)) c.val))

theorem boundary_origin
    {front : List Nat} {last : Nat} (p : Preparation front last) (g : RootGeometry p)
    (hLast : 1 < last) (block : Nat)
    (edge : RealStoredEdge (Frame.ofMountain (p.spliceMountain hLast (block + 1))))
    (hColumn : edge.lower.1.val = (p.spliceMountain hLast block).size)
    (D : Nat) (hDimension : MountainKeyDimension p.initial D) :
    BoundaryOrigin p g hLast block edge D := by
  obtain ⟨bound⟩ := splice_boundary_bound p hLast block edge hColumn D hDimension
  cases p.reduced_edge_key_origin g hLast bound.source with
  | retained old hEdge =>
    have hSource := bound.source_last
    have hMap := congrArg (fun e => e.lower.1.val) hEdge
    have hSame : (p.initial_pop_preserved_reduced.storedEdge old).lower.1.val = old.lower.1.val :=
      p.initial_pop_preserved_reduced.mapNode_column old.lower
    rw [hSame, hSource] at hMap
    have hBound : old.lower.1.val < p.initial.pop.size := old.lower.1.isLt
    rw [p.initial_pop_size] at hBound
    omega
  | lower old _hLastColumn hParent _hDegree hKey =>
    have hParentColumn : old.val.parent.1.val = bound.source.parent.1.val :=
      congrArg Ref.column hParent
    have hEval := Keys.eval_eq_of_model_eval_eq
      (bound.source.keyTemplate p.reduced_valid.toOrdered (D-1))
      (old.val.keyTemplate p.initial_valid.toOrdered (D-1)) (hKey (D-1))
      (copiedKeyColumn p.root.column (block * (front.length - p.root.column)))
    exact .lower old (bound.same.trans (decrement_band hLast hDimension old.val bound.source hParent bound.source_last))
      (by rw [bound.parent_column, ← hParentColumn])
      (bound.key_le.trans_eq hEval)
  | grafted old _hLastColumn hOldColumn hParent _hDegree hKey =>
    have hParentGood : old.parent.1.val < p.root.column :=
      (rawParent_column_lt p.initial_valid.toOrdered old.parent_eq).trans_eq hOldColumn
    have hParentColumn : old.parent.1.val = bound.source.parent.1.val := congrArg Ref.column hParent
    have hTargetParent : edge.parent.1.val = old.parent.1.val := by
      rw [bound.parent_column, ← hParentColumn, copiedKeyColumn, if_pos hParentGood]
    have hEval := Keys.eval_eq_of_model_eval_eq
      (bound.source.keyTemplate p.reduced_valid.toOrdered (D-1))
      (old.keyTemplate p.initial_valid.toOrdered (D-1)) (hKey (D-1))
      (copiedKeyColumn p.root.column (block * (front.length - p.root.column)))
    have hFixed : Keys.eval (old.keyTemplate p.initial_valid.toOrdered (D-1))
        (fun c => copiedKeyColumn p.root.column (block * (front.length - p.root.column)) c.val) =
        Keys.eval (old.keyTemplate p.initial_valid.toOrdered (D-1))
        (fun c => copiedKeyColumn p.root.column ((block + 1) * (front.length - p.root.column)) c.val) := by
      funext i
      simp only [Keys.eval, Pi.toLex_apply]
      cases ht : old.keyTemplate p.initial_valid.toOrdered (D-1) i with
      | none => rfl
      | some column =>
        have hGood := (old.keyTemplate_column_bound p.initial_valid.toOrdered ht).1.trans_lt hParentGood
        simp only [copiedKeyColumn, if_pos hGood]
    let preserved := PreservesColumns.pop_prefix p.initial
    have hOldBefore : old.lower.1.val < p.initial.pop.size := by
      rw [hOldColumn, p.initial_pop_size]
      exact p.root_before_last
    obtain ⟨prefixEdge, hPrefix⟩ := preserved.storedEdge_preimage p.initial_valid.toOrdered old hOldBefore
    have hPrefixChild : prefixEdge.lower.1.val = p.root.column :=
      (preserved.mapNode_column prefixEdge.lower).symm.trans
        ((congrArg (fun e => e.lower.1.val) hPrefix).trans hOldColumn)
    have hPrefixParent : old.parent.1.val = prefixEdge.parent.1.val := by
      rw [← hPrefix]
      exact preserved.mapNode_column prefixEdge.parent
    have hPrefixKey := preserved.storedEdge_key_eval (Label := Nat)
      p.initial_valid.pop.toOrdered p.initial_valid.toOrdered prefixEdge (D-1)
      (fun c => copiedKeyColumn p.root.column ((block + 1) * (front.length - p.root.column)) c.val)
    rw [hPrefix] at hPrefixKey
    change Keys.eval (old.keyTemplate p.initial_valid.toOrdered (D-1))
        (fun c => copiedKeyColumn p.root.column ((block + 1) * (front.length - p.root.column)) c.val) =
      Keys.eval (prefixEdge.keyTemplate p.initial_valid.pop.toOrdered (D-1))
        (fun c => copiedKeyColumn p.root.column ((block + 1) * (front.length - p.root.column)) c.val)
      at hPrefixKey
    have b := bound.same.trans (decrement_band hLast hDimension old bound.source hParent bound.source_last)
    have beq : band D old = band D prefixEdge := by
      rw [← hPrefix]
      simp only [band,PreservesColumns.storedEdge,preserved.mapNode_height]
    exact .grafted prefixEdge (b.trans beq) hPrefixChild (hTargetParent.trans hPrefixParent)
      (bound.key_le.trans_eq (hEval.trans (hFixed.trans hPrefixKey)))

end OmegaY.PTO

#print axioms OmegaY.PTO.boundary_origin
