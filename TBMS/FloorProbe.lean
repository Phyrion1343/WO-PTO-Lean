import TBMS.Reindex

/-! A sample for an arbitrary ordinal in the supported region. Its band
can be selected even when the ordinal is not a stored notation or endpoint. -/
namespace TBMS.Floor

open TBMS.Bands TBMS.Native TBMS.Geometry
noncomputable section

theorem band_probe {s : Finset Ordinal} (s0 : 0 ∉ s) {t : Ordinal}
    (inside : ∃ u ∈ s, t < u) :
    ∃ j : Fin s.card, ∀ u, u = 0 ∨ u ∈ s →
      (t < u ↔ (starts s)[j.val]'(by simp) < u) := by
  classical
  let above := s.filter (t < ·)
  obtain ⟨u,hu,ht⟩ := inside
  have inhabited : above.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,ht⟩⟩
  let e := above.min' inhabited
  have hem : e ∈ above := Finset.min'_mem above inhabited
  obtain ⟨hes,tle⟩ := Finset.mem_filter.mp hem
  obtain ⟨j,ej⟩ := upper_of_mem hes
  refine ⟨j,?_⟩
  rintro w (rfl | hw)
  · simp
  · obtain ⟨k,ek⟩ := upper_of_mem hw
    rw [start_lt_boundary s0 j (Or.inr hw),← ek,boundaryIndex_upper,Nat.lt_succ_iff]
    change t < upper s k ↔ j ≤ k
    constructor
    · intro tw
      apply (upper_increasing s).le_iff_le.mp
      rw [ej]
      exact Finset.min'_le above _ (Finset.mem_filter.mpr ⟨upper_mem s k,tw⟩)
    · intro jk
      exact tle.trans_le (ej ▸ (upper_increasing s).monotone jk)

theorem probe_profile {M : HeightModel} {x : Expr} {s t : Ordinal}
    (test : ∀ u, u = 0 ∨ u ∈ endpoints M x → (s < u ↔ t < u))
    {c : Column} (hc : c ∈ x.columns) (ac : Admitted M c.entries) {es : List Entry}
    (heads : es.map Prod.snd = c.entries.map Prod.snd) : profile M es s = profile M es t := by
  apply profile_congr_of_end_tests
  intro k hk
  have len : es.length = c.entries.length := by simpa using congrArg List.length heads
  obtain ⟨word,lookup,val⟩ := columnVerticals_end M c ac k (len ▸ hk)
  have endEq : entryStart M es (k+1) = wordHeight M word := by
    rw [val]
    simp only [entryStart,List.map_take,heads]
  rw [endEq]
  apply test
  by_cases z : wordHeight M word = 0
  · exact Or.inl z
  · exact Or.inr (mem_endpoints.mpr ⟨z,c,hc,word,List.mem_of_getElem? lookup,rfl⟩)

end
end TBMS.Floor
