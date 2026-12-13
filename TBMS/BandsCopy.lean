import TBMS.BandsArithmetic
import YesMetaZFC.BMS.Decomposition

/-! The bridge between native copied coefficients and the finite BMS matrix.
The coordinate-specific obligations are stated on the input: where each mask
is active, and what the sampled subtraction is on the active band. -/
namespace TBMS.Bands

open TBMS.Native YesMetaZFC.BMS

noncomputable def sampled (M : HeightModel) (starts : List Ordinal) (col : Column) : List Nat :=
  starts.map (profile M col.entries)

noncomputable def bandMatrix (M : HeightModel) (starts : List Ordinal) (cols : List Column) :
    BMSArray := cols.map (sampled M starts)

/-- Copying a block commutes with sampling, for the original two copy
algorithms. The two pointwise premises concern only the pre-copy state. -/
theorem sample_copyBlock (M : HeightModel) (starts : List Ordinal) (cols block : List Column)
    (first last : Column) (head : block.head? = some first)
    (bad root w : Nat) (off : List Entry) (threshold : Nat → Vertical)
    (hc : ∀ c ∈ block, Admitted M c.entries)
    (ho : Admitted M off) (ht : ∀ i h, h ∈ threshold i → M.admits h)
    (active : ∀ i < block.length, ∀ j (hj : j < starts.length),
      starts[j] < wordHeight M (threshold i) ↔
        ascending (bandMatrix M starts cols) bad root i j = true)
    (delta : ∀ i < block.length, ∀ j (hj : j < starts.length),
      starts[j] < wordHeight M (threshold i) →
      profile M off starts[j] = profile M last.entries starts[j] - profile M first.entries starts[j]) :
    bandMatrix M starts (block.mapIdx (fun i c => copyColumn c off (threshold i) w)) =
      copyBlock (bandMatrix M starts cols) (bandMatrix M starts block) bad root w
        (sampled M starts last) := by
  apply List.ext_getElem (by simp [bandMatrix, copyBlock])
  intro i hi _
  have hi' : i < block.length := by simpa [bandMatrix] using hi
  simp only [bandMatrix, copyBlock, List.getElem_map, List.getElem_mapIdx]
  apply List.ext_getElem (by simp [sampled])
  intro j hj _
  have hj' : j < starts.length := by simpa [sampled] using hj
  have firstRow : ((block.map (sampled M starts)).head?.getD [])[j]? =
      some (profile M first.entries starts[j]) := by
    rw [List.head?_map, head]
    simp [sampled, hj']
  have lastRow : (starts.map (profile M last.entries))[j]? = some (profile M last.entries starts[j]) := by
    simp [hj']
  simp only [sampled, List.getElem_map, List.getElem_mapIdx]
  rw [profile_copyColumn M _ _ _ _ (hc _ (List.getElem_mem ..)) ho (ht i)]
  by_cases inside : starts[j] < wordHeight M (threshold i)
  · have yes := (active i hi' j hj').mp inside
    simp only [bandMatrix] at yes
    simp only [inside, ↓reduceIte, yes, firstRow, lastRow]
    rw [delta i hi' j hj' inside, Nat.mul_comm]
  · have no : ascending (bandMatrix M starts cols) bad root i j = false :=
      Bool.eq_false_iff.mpr (fun h => inside ((active i hi' j hj').mpr h))
    simp only [bandMatrix] at no
    simp [inside, no]

end TBMS.Bands
