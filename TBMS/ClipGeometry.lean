import TBMS.Clip
import TBMS.Reindex
import TBMS.OuterDomain

namespace TBMS.Geometry
open TBMS.Bands TBMS.Native YesMetaZFC.BMS
noncomputable section

structure ShorterColumn (M : HeightModel) (old new : Column) : Prop where
  admitted : Admitted M new.entries
  positive : ∀ e ∈ new.entries, 0 < e.1
  shorter : physicalHeight M new < physicalHeight M old
  agreeBelow : ∀ t < physicalHeight M new, profile M new.entries t = profile M old.entries t

namespace ShorterColumn
variable {M : HeightModel} {a b : Column} (data : ShorterColumn M a b)
include data

theorem newHeads (p : Expr) (heads : ∀ c ∈ (p.snoc a).columns, Admitted M c.entries) :
    ∀ c ∈ (p.snoc b).columns, Admitted M c.entries := by
  intro c hc
  rcases List.mem_append.mp hc with pre | final
  · exact heads c (List.mem_append_left _ pre)
  · exact List.mem_singleton.mp final ▸ data.admitted

theorem newPositive (p : Expr) (positive : PositiveColumns (p.snoc a).columns) :
    PositiveColumns (p.snoc b).columns := by
  intro c hc
  rcases List.mem_append.mp hc with pre | final
  · exact positive c (List.mem_append_left _ pre)
  · exact List.mem_singleton.mp final ▸ data.positive

theorem bound (p : Expr) : heightBound M (p.snoc b) ≤ heightBound M (p.snoc a) := by
  apply Finset.sup_le
  intro t ht
  obtain ⟨nz,c,hc,v,hv,rfl⟩ := mem_endpoints.mp ht
  rcases List.mem_append.mp hc with pre | final
  · exact Finset.le_sup (f := id) (mem_endpoints.mpr ⟨nz,c,List.mem_append_left _ pre,v,hv,rfl⟩)
  · obtain rfl := List.mem_singleton.mp final
    have lower := (endpoint_le_height M _ data.admitted hv).trans data.shorter.le
    rcases height_zero_or_mem (M := M) (x := p.snoc a) (c := a) (by simp [Expr.columns]) with hz | hm
    · exact lower.trans (hz ▸ zero_le)
    · exact lower.trans (Finset.le_sup (f := id) hm)

private theorem onGrid (p : Expr) {s : Finset Ordinal} (s0 : 0 ∉ s)
    (sub : endpoints M (p.snoc b) ⊆ s) :
    ClippedColumn (sampled M (starts s) a) (sampled M (starts s) b)
      (boundaryIndex s (physicalHeight M b)) := by
  have coord : physicalHeight M b = 0 ∨ physicalHeight M b ∈ s :=
    (height_zero_or_mem (M := M) (x := p.snoc b) (c := b) (by simp [Expr.columns])).imp_right (fun h => sub h)
  have maxRow : boundaryIndex s (physicalHeight M b) ≤ s.card := by
    unfold boundaryIndex
    split <;> first | exact Fin.isLt _ | exact Nat.zero_le _
  constructor
  · intro j hj
    have hs : j < (starts s).length := by simp; omega
    have before := (start_lt_boundary s0 ⟨j,by omega⟩ coord).mpr hj
    simp [sampled,List.getElem?_map,List.getElem?_eq_getElem hs,data.agreeBelow _ before]
  · intro j hj
    by_cases hs : j < s.card
    · have through := (start_lt_boundary s0 ⟨j,hs⟩ coord).not.mpr (not_lt.mpr hj)
      have ord := (physicalHeight_eq_sum M b data.admitted)
      have zero : profile M b.entries ((starts s)[j]'(by simpa using hs)) = 0 := by
        apply Nat.eq_zero_of_not_pos
        rw [profile_pos_iff M b.entries data.positive, ←ord]
        exact through
      simp [sampled,List.getElem?_map,List.getElem?_eq_getElem (show j < (starts s).length by simpa using hs),zero]
    · simp [sampled,List.getElem?_map,List.getElem?_eq_none (show (starts s).length ≤ j by simp; omega)]

omit data in
private theorem unit_off (M : HeightModel) (x : Expr) (s : Finset Ordinal)
    (j : Nat) (hs : s.card ≤ j) : UnitRow (bandMatrix M (starts s) x.columns) j := by
  let m := bandMatrix M (starts s) x.columns
  have cells (i : Nat) : entry? m i j = none := by
    cases h : x.columns[i]? with
    | none => simp [m,entry?,bandMatrix,List.getElem?_map,h]
    | some c =>
      simp [m,entry?,bandMatrix,sampled,List.getElem?_map,h,
        List.getElem?_eq_none (show (starts s).length ≤ j by simpa using hs)]
  intro i
  have nop : parent j m i = none := by
    cases hp : parent j m i with
    | none => rfl
    | some q =>
      obtain ⟨_,_,_,bad,_⟩ := parent_some_entry_lt hp
      simp [cells] at bad
  change value m j i = (parent j m i).elim 0 _
  simp [nop,value,cells]

theorem units (p : Expr) (heads : ∀ c ∈ (p.snoc a).columns, Admitted M c.entries)
    (pos : PositiveColumns (p.snoc a).columns)
    (unit : ∀ j, UnitRow (matrixOf M (p.snoc a)) j) :
    ∀ j, UnitRow (matrixOf M (p.snoc b)) j := by
  let old := endpoints M (p.snoc a)
  let new := endpoints M (p.snoc b)
  let common := old ∪ new
  have oz : 0 ∉ old := by simp [old,endpoints]
  have nz : 0 ∉ new := by simp [new,endpoints]
  have cz : 0 ∉ common := by simp [common,oz,nz]
  have os : old ⊆ common := Finset.subset_union_left
  have ns : new ⊆ common := Finset.subset_union_right
  have fine : ∀ j, UnitRow (bandMatrix M (starts common) (p.snoc a).columns) j :=
    fun j => (unit_refines heads pos oz cz (fun _ h => h) os j).mpr (unit _)
  have changed (j : Nat) : UnitRow (bandMatrix M (starts common) (p.snoc b).columns) j := by
    have clip := data.onGrid p cz ns
    have h := clip.units (bandMatrix M (starts common) p.columns)
      (by simpa [bandMatrix,Expr.columns] using fine) j
    simpa [bandMatrix,Expr.columns] using h
  intro j
  by_cases inside : j < new.card
  · let fi := inclusion ns ⟨j,inside⟩
    have proof := (unit_refines (data.newHeads p heads) (data.newPositive p pos) nz cz
      (fun _ h => h) ns fi.val).mp (changed fi.val)
    simpa [fi, project_at, matrixOf, new] using proof
  · exact unit_off M _ new j (le_of_not_gt inside)

theorem transition (p : Expr) (heads : ∀ c ∈ (p.snoc a).columns, Admitted M c.entries)
    (pos : PositiveColumns (p.snoc a).columns) (Θ : Ordinal) (bound : heightBound M (p.snoc a) ≤ Θ) :
    TBMS.BandTransition (encode M (p.snoc b) (by simp) Θ ((data.bound p).trans bound))
      (encode M (p.snoc a) (by simp) Θ bound) := by
  let A := encode M (p.snoc a) (by simp) Θ bound
  let B := encode M (p.snoc b) (by simp) Θ ((data.bound p).trans bound)
  let old := endpoints M (p.snoc a)
  let new := endpoints M (p.snoc b)
  let common := old ∪ new
  have oz : 0 ∉ old := by simp [old,endpoints]
  have nz : 0 ∉ new := by simp [new,endpoints]
  have cz : 0 ∉ common := by simp [common,oz,nz]
  have os : old ⊆ common := Finset.subset_union_left
  have ns : new ⊆ common := Finset.subset_union_right
  have widths : B.matrix.raw.length = A.matrix.raw.length := by simp [A,B,encode,width,Expr.columns]
  let matchCol (i : Fin B.matrix.raw.length) : Fin A.matrix.raw.length := ⟨i.val,widths ▸ i.isLt⟩
  have newHeads := data.newHeads p heads
  have newPos := data.newPositive p pos
  let transport : TBMS.EdgeTransport A.matrix A.endpoint B := {
    col := matchCol
    increasing := fun _ _ h => h
    edges := by
      intro j i k edge
      let ji : Fin new.card := ⟨j,B.supported edge⟩
      let q := inclusion ns ji
      let q' := project os q.val
      have fine : isAncestor (bandMatrix M (starts common) (p.snoc b).columns) q.val i.val k.val = true := by
        rw [ancestor_refines newHeads newPos nz cz (fun _ h => h) ns, project_at]
        change isAncestor (normalized M new (p.snoc b)).raw j i.val k.val = true at edge
        simpa [normalized,ZeroY.bms_isAncestor_trimZeroRows] using edge
      have oldFine : isAncestor (bandMatrix M (starts common) (p.snoc a).columns) q.val i.val k.val = true := by
        have clip := data.onGrid p cz ns
        exact clip.edges (bandMatrix M (starts common) p.columns) _ _ _
          (by simpa [bandMatrix,Expr.columns] using fine) |> fun s => by simpa [bandMatrix,Expr.columns] using s
      have oldAnc : isAncestor (normalized M old (p.snoc a)).raw q' i.val k.val = true := by
        rw [ancestor_refines heads pos oz cz (fun _ h => h) os] at oldFine
        simpa [normalized,ZeroY.bms_isAncestor_trimZeroRows] using oldFine
      have inOld : q' < old.card := supported M old (p.snoc a) oldAnc
      refine ⟨⟨q',inOld⟩, ?_, oldAnc⟩
      change upper new ji ≤ upper old ⟨q',inOld⟩
      rw [←upper_inclusion ns ji]
      exact upper_le_project os q inOld }
  apply TBMS.BandTransition.refine transport
  · apply Fin.ext
    change B.matrix.raw.length-1 = A.matrix.raw.length-1
    rw [widths]
  · exact data.shorter

end ShorterColumn
end
end TBMS.Geometry
