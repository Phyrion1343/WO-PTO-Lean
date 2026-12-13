import TBMS.Geometry
import TBMS.UnitCopy

/-! Exact geometric descent for a zero final column. The old can contain
arbitrary ordinal heights. Zero contributes no new row boundary. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native YesMetaZFC.BMS

@[simp] theorem endpoints_snoc_zero (M : HeightModel) (p : Expr) :
    endpoints M (p.snoc .nil) = endpoints M p := by
  simp [endpoints,Expr.columns,columnVerticals,Column.entries]

@[simp] theorem heightBound_snoc_zero (M : HeightModel) (p : Expr) :
    heightBound M (p.snoc .nil) = heightBound M p := by simp [heightBound]

private theorem prefix_ancestor (old : BMSArray) (c : List Nat) {i k : Nat}
    (hk : k < old.length) (j : Nat) :
    isAncestor (trimZeroRows old) j i k = isAncestor (trimZeroRows (old ++ [c])) j i k := by
  rw [ZeroY.bms_isAncestor_trimZeroRows, ZeroY.bms_isAncestor_trimZeroRows]
  have takeEq : (old ++ [c]).take old.length = old := by simp
  have h := ZeroY.bms_isAncestor_take (array := old ++ [c]) (count := old.length)
    (column := k) (by simpa only [takeEq] using hk) j i
  simpa only [takeEq] using h

private theorem upper_congr {s t : Finset Ordinal} (eq : s = t)
    (i : Fin s.card) (j : Fin t.card) (same : i.val = j.val) : upper s i = upper t j := by
  subst t
  cases Fin.ext same
  rfl

theorem deletion_transition (M : HeightModel) (p : Expr) (live : p ≠ .nil) (Θ : Ordinal)
    (bound : heightBound M p ≤ Θ) :
    TBMS.BandTransition (encode M p live Θ bound)
      (encode M (p.snoc .nil) (by simp) Θ (by simpa using bound)) := by
  let A := encode M (p.snoc .nil) (by simp) Θ (by simpa using bound)
  let B := encode M p live Θ bound
  have bwidth : B.matrix.raw.length = p.columns.length := width .. 
  have awidth : A.matrix.raw.length = p.columns.length + 1 := by simp [A,encode,Expr.columns]
  let place (i : Fin B.matrix.raw.length) : Fin A.matrix.raw.length :=
    ⟨i.val, by have := i.isLt; omega⟩
  have length : A.count = B.count := congrArg Finset.card (endpoints_snoc_zero M p)
  let t : TBMS.EdgeTransport A.matrix A.endpoint B := {
    col := place
    increasing := fun _ _ h => h
    edges := by
      intro j i k h
      let q : Fin A.count := ⟨j,length ▸ B.supported h⟩
      refine ⟨q, ?_, ?_⟩
      · apply le_of_eq
        apply Subtype.ext
        exact upper_congr (endpoints_snoc_zero M p).symm _ _ rfl
      · change isAncestor (normalized M (endpoints M (p.snoc .nil)) (p.snoc .nil)).raw j i.val k.val = true
        rw [endpoints_snoc_zero]
        have hOld : isAncestor (normalized M (endpoints M p) p).raw j i.val k.val = true := h
        simp only [normalized,bandMatrix, Expr.columns, List.map_append,List.map_singleton] at hOld ⊢
        rw [← prefix_ancestor _ _ (by simpa only [List.length_map,← bwidth] using k.isLt)]
        exact hOld }
  apply TBMS.BandTransition.trim t
  change B.matrix.raw.length - 1 < A.matrix.raw.length - 1
  have hb := B.nonempty
  omega

end TBMS.Geometry

