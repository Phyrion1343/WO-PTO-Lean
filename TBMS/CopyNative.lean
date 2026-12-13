import TBMS.CopyGeometry
import TBMS.CopyEndpoints
import TBMS.PhysicalDomain
import TBMS.BandsNativeSuccessor

/-! Successor copying with any admissible ordinal heights. All hypotheses
are properties of the source. The child's stored widths, unit equations
and geometric edge transport are derived from the original indexed FS. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native YesMetaZFC.BMS

noncomputable section

theorem copied_columns_marked {M : HeightModel} {adm : Admissible M} {pre : Expr}
    {c : Column} {v : Nat} (cert : NativeSuccessorSpec M adm pre c v)
    (ad : ∀ k ∈ (pre.snoc (c.snoc v one)).columns, Admitted M k.entries)
    {n : Nat} {y : Expr} (hy : fs (pre.snoc (c.snoc v one)) n = some y) :
    ∀ k ∈ y.columns, Admitted M k.entries ∧
      Marked M (Allowed M (pre.snoc (c.snoc v one))) 0 (k.entries.map Prod.snd) := by
  let x := pre.snoc (c.snoc v one)
  let P := Allowed M x
  have original {k : Column} (hk : k ∈ x.columns) : Admitted M k.entries ∧ Marked M P 0 (k.entries.map Prod.snd) :=
    ⟨ad _ hk,original_marked hk (ad _ hk)⟩
  have last : c.snoc v one ∈ x.columns := by simp [x,Expr.columns]
  have off : Marked M P 0 (cert.data.offset.map Prod.snd) := cert.offset_heads ▸ (original last).2
  obtain ⟨z,hz,cols⟩ := assembledBlocks pre cert.data cert.cuts cert.nonempty
    (fun _ hi => (cert.cut_spec _ hi).1) n
  have same : z = y := by
    change expandSuccessor pre (c.snoc v one) n = some y at hy
    simpa [expandSuccessor,cert.input,hz] using hy
  subst z
  intro k hk
  rw [cols] at hk
  rcases List.mem_append.mp hk with old | fresh
  · exact original (List.mem_append_left _ old)
  obtain ⟨w,_,hm⟩ := List.mem_flatMap.mp fresh
  obtain ⟨i,hi,eqn⟩ := List.mem_iff_getElem.mp hm
  have live : i < pre.columns.length-cert.data.root := by simpa using hi
  rw [List.getElem_mapIdx] at eqn
  subst k
  have inside : i < (pre.columns.drop cert.data.root).length := by simpa using live
  have blockMem := List.getElem_mem (l := pre.columns.drop cert.data.root) inside
  have old := original (List.mem_append_left [c.snoc v one] (List.mem_of_mem_drop blockMem))
  exact copy_marked M P _ _ _ _ old.1 cert.offset_admitted (cert.cut_admitted i)
    old.2 off (grid_word_marked adm ad (cert.cut_spec i live).2)

theorem physical_copy {M : HeightModel} (adm : Admissible M) {pre : Expr} {c : Column} {v n : Nat}
    {y : Expr} (h : PhysicalDomain M (pre.snoc (c.snoc v one)))
    (hy : fs (pre.snoc (c.snoc v one)) n = some y) :
    PhysicalDomain M y ∧ endpoints M y ⊆ endpoints M (pre.snoc (c.snoc v one)) ∧
      ∃ _context : ExpansionContext (normalized M (endpoints M (pre.snoc (c.snoc v one))) (pre.snoc (c.snoc v one))),
      ((normalized M (endpoints M (pre.snoc (c.snoc v one))) (pre.snoc (c.snoc v one))).expand n).raw =
        (normalized M (endpoints M (pre.snoc (c.snoc v one))) y).raw := by
  let x := pre.snoc (c.snoc v one)
  let s := endpoints M x
  let A := normalized M s x
  obtain ⟨cert⟩ := native_successor_spec M adm pre c v h.admitted (h.agreement adm) h.unit
  have typed := copied_columns_marked cert h.admitted hy
  have ad : ∀ d ∈ y.columns, Admitted M d.entries := fun d hd => (typed d hd).1
  have reg := fs_regular _ h.regular _ hy
  have sub : endpoints M y ⊆ s := by
    intro t ht
    obtain ⟨ne,d,hd,w,hw,rfl⟩ := mem_endpoints.mp ht
    exact ((column_marked_iff M _ d (ad d hd)).mp (typed d hd).2 w hw).resolve_left ne
  obtain ⟨z,hz,eqn⟩ := cert.square h.admitted n
  cases Option.some.inj (hz.symm.trans hy)
  have raw : A.raw = sourceMatrix M x := normalized_raw M x h.admitted h.regular.positive
  have square : bandMatrix M (starts s) y.columns = expandRaw A.raw n := by rw [raw]; exact eqn
  have unit := unit_expandRaw A (raw ▸ h.unit) n
  have coarse := unit_coarsen ad reg.positive (s := endpoints M y) (t := s)
    (by simp [endpoints]) (by simp [s,endpoints]) (fun _ ht => ht) sub (square ▸ unit)
  obtain ⟨ctx⟩ := exists_expansionContext_of_maximalParentRow_eq_some
    (array := A) (by rw [raw]; exact cert.maximal)
  exact ⟨⟨reg,ad,coarse⟩,sub,ctx,congrArg trimZeroRows square.symm⟩

end
end TBMS.Geometry
