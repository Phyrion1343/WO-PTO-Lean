import TBMS.Reindex
import TBMS.UnitCopy

/-! Given the same-index identity on the old grid, transfer every copied
ancestor to the child's canonical partition. The source and target may
have different finite row counts. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native YesMetaZFC.BMS

noncomputable section

theorem bound_of_endpoints_subset {M : HeightModel} {a b : Expr}
    (sub : endpoints M b ⊆ endpoints M a) : heightBound M b ≤ heightBound M a :=
  Finset.sup_le (fun _ hr => Finset.le_sup (f := id) (sub hr))

theorem copy_transition {M : HeightModel} {old child : Expr} (Θ : Ordinal)
    (live : old ≠ .nil) (childLive : child ≠ .nil) (bound : heightBound M old ≤ Θ)
    (sub : endpoints M child ⊆ endpoints M old)
    (childAd : ∀ c ∈ child.columns, Admitted M c.entries)
    (childPos : ∀ c ∈ child.columns, ∀ e ∈ c.entries, 0 < e.1)
    (n : Nat) (context : ExpansionContext (normalized M (endpoints M old) old))
    (sameIndex : ((normalized M (endpoints M old) old).expand n).raw =
      (normalized M (endpoints M old) child).raw) :
    TBMS.BandTransition
      (encode M child childLive Θ ((bound_of_endpoints_subset sub).trans bound))
      (encode M old live Θ bound) := by
  let A := encode M old live Θ bound
  let B := encode M child childLive Θ ((bound_of_endpoints_subset sub).trans bound)
  let C := A.matrix.expand n
  have oldWidth : C.raw.length = child.columns.length := sameIndex ▸ width ..
  have childWidth : B.matrix.raw.length = child.columns.length := width ..
  let col (i : Fin B.matrix.raw.length) : Fin C.raw.length := ⟨i.val,by have := i.isLt; omega⟩
  apply TBMS.BandTransition.copy context n
  refine ⟨col, fun _ _ h => h, ?_⟩
  intro j i k edge
  let row : Fin (endpoints M child).card := ⟨j, B.supported edge⟩
  let q := inclusion sub row
  refine ⟨q, ?_, ?_⟩
  · change upper (endpoints M child) row ≤ upper (endpoints M old) q
    exact (upper_inclusion sub row).symm.le
  · change isAncestor ((normalized M (endpoints M old) old).expand n).raw q.val i.val k.val = true
    rw [sameIndex]
    change isAncestor (trimZeroRows _) q.val i.val k.val = true
    rw [ZeroY.bms_isAncestor_trimZeroRows]
    have h := ancestor_refines childAd childPos (by simp [endpoints]) (by simp [endpoints])
      (s := endpoints M child) (fun _ h => h) sub q.val i.val k.val
    rw [show project sub q.val = j from project_at sub row] at h
    rw [h]
    change isAncestor (trimZeroRows _) j i.val k.val = true at edge
    rwa [ZeroY.bms_isAncestor_trimZeroRows] at edge

end
end TBMS.Geometry
