import TBMS.PhysicalDomain
import TBMS.BandsOmega
import TBMS.FloorLimit

namespace TBMS.Geometry

open TBMS.Native TBMS.Bands YesMetaZFC.BMS

noncomputable section

/-- For any admitted height h, the bad row of this source is at h and its
two physical columns sample to the zero and one columns on the true grid. -/
theorem successorSeed_mem {M : HeightModel} (adm : Admissible M)
    {h : Expr} (hh : M.admits h) (reg : h.Regular) : PhysicalDomain M (successorSeed h) := by
  let c := successorSeedColumn h
  let x := successorSeed h
  let s := endpoints M x
  have cols : x.columns = [Column.nil,c] := rfl
  have ac : Admitted M c.entries := by
    intro e he
    simp [c,successorSeedColumn,Column.entries] at he
    rcases he with rfl | rfl
    · exact hh
    · exact adm.one_mem
  have allAd : ∀ d ∈ x.columns, Admitted M d.entries := by
    simp only [cols,List.mem_cons,List.not_mem_nil,or_false]
    rintro d (rfl | rfl)
    · simp [Column.entries,Admitted]
    · exact ac
  have atRow (j : Fin s.card) :
      profile M c.entries ((starts s)[j.val]'(by simp)) = 1 := by
    let t := (starts s)[j.val]'(by simp)
    obtain ⟨_,d,hd,z,hz,eqn⟩ := mem_endpoints.mp (upper_mem s j)
    simp only [cols,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | hd
    · simp [columnVerticals,Column.entries] at hz
    subst d
    have small : t < physicalHeight M c :=
      (start_lt_upper s (by simp [s,endpoints]) j).trans_le (eqn ▸ endpoint_le_height M c ac hz)
    rw [physicalHeight_eq_sum M _ ac] at small
    change TBMS.Floor.rows M (TBMS.Floor.refine .nil 1 [h,one]) t = 1
    rw [TBMS.Floor.profile_refine]
    change t < wordHeight M [h,one] at small
    simp only [TBMS.Floor.span,Column.entries,List.map_nil,wordHeight,not_lt_zero,if_false,zero_add] at *
    simp_all
  have a : sampled M (starts s) Column.nil = List.replicate s.card 0 := by
    apply List.ext_getElem (by simp [sampled])
    intro j hj _
    simp [sampled,Column.entries,profile]
  have b : sampled M (starts s) c = List.replicate s.card 1 := by
    apply List.ext_getElem (by simp [sampled])
    intro j hj _
    simpa [sampled] using atRow ⟨j,by simpa [sampled] using hj⟩
  have eqn : matrixOf M x = seed s.card := by
    change (x.columns.map (sampled M (starts s))) = _
    rw [cols]
    simp [seed,a,b]
  refine ⟨?_,allAd,?_⟩
  · exact ⟨(tower_regular 0),(fun e => nomatch e),⟨⟨trivial,by decide,reg⟩,by decide,tower_regular 0⟩⟩
  · change ∀ j, UnitRow (matrixOf M x) j
    rw [eqn,unit_iff_depthRegular]
    exact (ZeroY.seed_structural _).1

end
end TBMS.Geometry
