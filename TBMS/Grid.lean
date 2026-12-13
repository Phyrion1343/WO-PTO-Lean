import TBMS.Geometry
import TBMS.BandsThreshold

/-! Index the stored native endpoints in exactly the finite matrix used by
semantic reflection. Index zero denotes the bottom. An endpoint with index
j+1 is the upper boundary of matrix row j. -/
namespace TBMS.Geometry

open TBMS.Bands TBMS.Native

noncomputable section

def boundaryIndex (s : Finset Ordinal) (t : Ordinal) : Nat :=
  if h : t ∈ s then ((s.orderIsoOfFin rfl).symm ⟨t,h⟩).val+1 else 0

@[simp] theorem boundaryIndex_upper (s : Finset Ordinal) (j : Fin s.card) :
    boundaryIndex s (upper s j) = j.val+1 := by
  rw [boundaryIndex, dif_pos (upper_mem s j)]
  change ((s.orderIsoOfFin rfl).symm ((s.orderIsoOfFin rfl) j)).val+1 = _
  rw [OrderIso.symm_apply_apply]

theorem upper_of_mem {s : Finset Ordinal} {t : Ordinal} (ht : t ∈ s) :
    ∃ j, upper s j = t := ⟨(s.orderIsoOfFin rfl).symm ⟨t,ht⟩,
      congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨t,ht⟩)⟩

theorem valid_boundary_lt {s : Finset Ordinal} (h0 : 0 ∉ s) {t u : Ordinal}
    (ht : t = 0 ∨ t ∈ s) (hu : u = 0 ∨ u ∈ s) :
    t < u ↔ boundaryIndex s t < boundaryIndex s u := by
  rcases ht with rfl | ht <;> rcases hu with rfl | hu
  · simp
  · obtain ⟨j,rfl⟩ := upper_of_mem hu
    have hp : 0 < upper s j := lt_of_le_of_ne zero_le (fun z => h0 (by rw [z]; exact hu))
    simp [hp,boundaryIndex,h0,hu]
  · simp [boundaryIndex,h0]
  · obtain ⟨j,rfl⟩ := upper_of_mem ht
    obtain ⟨k,rfl⟩ := upper_of_mem hu
    rw [boundaryIndex_upper, boundaryIndex_upper]
    exact (upper_increasing s).lt_iff_lt.trans Nat.succ_lt_succ_iff.symm

theorem start_lt_upper (s : Finset Ordinal) (h0 : 0 ∉ s) (j : Fin s.card) :
    (starts s)[j.val]'(by simp) < upper s j := by
  simp only [starts, List.getElem_ofFn]
  split
  · exact lt_of_le_of_ne zero_le (fun eq => h0 (by rw [eq]; exact upper_mem s j))
  · apply upper_increasing
    change j.val-1 < j.val
    omega

theorem start_lt_boundary {s : Finset Ordinal} (h0 : 0 ∉ s) (j : Fin s.card)
    {t : Ordinal} (ht : t = 0 ∨ t ∈ s) :
    (starts s)[j.val]'(by simp) < t ↔ j.val < boundaryIndex s t := by
  rcases ht with rfl | ht
  · simp [boundaryIndex,h0]
  obtain ⟨k,rfl⟩ := upper_of_mem ht
  rw [boundaryIndex_upper]
  simp only [starts, List.getElem_ofFn]
  split
  · rename_i eq
    have hp : 0 < upper s k := lt_of_le_of_ne zero_le (fun z => h0 (by rw [z]; exact ht))
    simp [eq,hp]
  · rw [(upper_increasing s).lt_iff_lt]
    change j.val - 1 < k.val ↔ _
    omega

/-- Use the ordinal partition itself to index native endpoint words. -/
def nativeGrid (M : HeightModel) (adm : Admissible M) (x : Expr) : EndpointGrid where
  present v := Canonical M v ∧ (wordHeight M v = 0 ∨ wordHeight M v ∈ endpoints M x)
  index v := boundaryIndex (endpoints M x) (wordHeight M v)
  less := by
    intro a b ha hb
    have cmp := verticalCmp_spec M adm.positive a b ha.1.1 hb.1.1 ha.1.2 hb.1.2
    rw [← valid_boundary_lt (by simp [endpoints]) ha.2 hb.2]
    cases e : verticalCmp a b <;> simp_all [le_of_lt]

theorem nativeGrid_bottom (M : HeightModel) (adm : Admissible M) (x : Expr) :
    (nativeGrid M adm x).present [] ∧ (nativeGrid M adm x).index [] = 0 := by
  simp [nativeGrid, Canonical, wordHeight, boundaryIndex, endpoints]

theorem nativeGrid_stored (M : HeightModel) (adm : Admissible M) (x : Expr)
    {c : Column} (inSource : c ∈ x.columns) (hc : Admitted M c.entries)
    {v : Vertical} (hv : v ∈ columnVerticals c) : (nativeGrid M adm x).present v := by
  refine ⟨columnVerticals_canonical M c hc v hv, ?_⟩
  by_cases eq : wordHeight M v = 0
  · exact .inl eq
  · exact .inr (mem_endpoints.mpr ⟨eq,c,inSource,v,hv,rfl⟩)

theorem nativeGrid_index_le (M : HeightModel) (adm : Admissible M) (x : Expr) (v : Vertical) :
    (nativeGrid M adm x).index v ≤ (endpoints M x).card := by
  change boundaryIndex (endpoints M x) (wordHeight M v) ≤ _
  unfold boundaryIndex
  split
  · exact (Fin.isLt _)
  · exact Nat.zero_le _

theorem nativeGrid_start_lt (M : HeightModel) (adm : Admissible M) (x : Expr) (v : Vertical)
    (hv : (nativeGrid M adm x).present v) (j : Fin (endpoints M x).card) :
    (starts (endpoints M x))[j.val]'(by simp) < wordHeight M v ↔
      j.val < (nativeGrid M adm x).index v :=
  start_lt_boundary (by simp [endpoints]) j hv.2

theorem start_at_index {s : Finset Ordinal} (s0 : 0 ∉ s) {a : Ordinal}
    (ha : a = 0 ∨ a ∈ s) (hi : boundaryIndex s a < s.card) :
    (starts s)[boundaryIndex s a]'(by simpa using hi) = a := by
  rcases ha with rfl | ha
  · simp [starts,boundaryIndex,s0]
  obtain ⟨j,rfl⟩ := upper_of_mem ha
  simp [starts, boundaryIndex_upper]

theorem nativeGrid_start_at (M : HeightModel) (adm : Admissible M) (x : Expr) (v : Vertical)
    (hv : (nativeGrid M adm x).present v)
    (hi : (nativeGrid M adm x).index v < (endpoints M x).card) :
    (starts (endpoints M x))[(nativeGrid M adm x).index v]'(by simpa using hi) = wordHeight M v :=
  start_at_index (by simp [endpoints]) hv.2 hi

theorem nativeGrid_word_at (M : HeightModel) (adm : Admissible M) (x : Expr)
    (ad : ∀ c ∈ x.columns, Admitted M c.entries) (j : Fin (endpoints M x).card) :
    ∃ v, (nativeGrid M adm x).present v ∧ (nativeGrid M adm x).index v = j.val := by
  obtain ⟨k,hk⟩ := j
  cases k with
  | zero => exact ⟨[],nativeGrid_bottom M adm x⟩
  | succ k =>
    let i : Fin (endpoints M x).card := ⟨k,by omega⟩
    obtain ⟨_,c,hc,v,hv,eqn⟩ := mem_endpoints.mp (upper_mem (endpoints M x) i)
    exact ⟨v, nativeGrid_stored M adm x hc (ad c hc) hv, by
      change boundaryIndex (endpoints M x) (wordHeight M v) = k+1
      rw [eqn,boundaryIndex_upper]⟩

theorem nativeGrid_adjacent (M : HeightModel) (adm : Admissible M) (x : Expr)
    (ad : ∀ c ∈ x.columns, Admitted M c.entries) {v t : Vertical}
    (hv : (nativeGrid M adm x).present v) (ht : (nativeGrid M adm x).present t)
    (adj : wordHeight M t = wordHeight M v + 1) :
    (nativeGrid M adm x).index t = (nativeGrid M adm x).index v + 1 := by
  let G := nativeGrid M adm x
  have ord {a b : Vertical} (ha : G.present a) (hb : G.present b) :
      wordHeight M a < wordHeight M b ↔ G.index a < G.index b :=
    valid_boundary_lt (by simp [endpoints]) ha.2 hb.2
  have hvt : G.index v < G.index t :=
    (ord hv ht).mp (adj ▸ Order.lt_succ _)
  change G.index t = G.index v + 1
  by_contra neq
  have gap : G.index v + 1 < G.index t := by omega
  let j : Fin (endpoints M x).card :=
    ⟨G.index v+1,gap.trans_le (nativeGrid_index_le M adm x t)⟩
  obtain ⟨w,hw,eq⟩ := nativeGrid_word_at M adm x ad j
  have vw := (ord hv hw).mpr (show G.index v < G.index w from eq ▸ Nat.lt_succ_self _)
  have wt := (ord hw ht).mpr (show G.index w < G.index t from eq ▸ gap)
  rw [adj,← Order.succ_eq_add_one,Order.lt_succ_iff] at wt
  exact vw.not_ge wt

end
end TBMS.Geometry

