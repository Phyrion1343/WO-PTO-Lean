import TBMS.WellOrdering

/-! A payment at successor height t+1 reads the band containing offset t. -/
namespace TBMS.PTO
open Native Bands Geometry Floor Relation YesMetaZFC.BMS
noncomputable section
variable {M : HeightModel} {x : Expr} {a b c : Nat} {t u : Ordinal}

def Edge (M : HeightModel) (x : Expr) (i : Ordinal) (a b : Nat) : Prop :=
  ∃ j : Fin (endpoints M x).card, i < upper (endpoints M x) j ∧
    isAncestor (matrixOf M x) j.val a b = true

theorem Edge.lt (h : Edge M x t a b) : a < b := by
  obtain ⟨_,_,q⟩ := h
  exact isAncestor_lt q

theorem Edge.right (h : Edge M x t a b) : b < x.columns.length := by
  obtain ⟨_,_,q⟩ := h
  obtain ⟨_,_,_,hb,_⟩ := ancestor_entries_lt q
  by_contra! l
  have g : (matrixOf M x).length ≤ b := by simpa [matrixOf,bandMatrix] using l
  simp [entry?,List.getElem?_eq_none g] at hb

theorem Edge.lower (h : Edge M x t a b) (l : u ≤ t) : Edge M x u a b := by
  obtain ⟨j,g,q⟩ := h
  exact ⟨j,l.trans_lt g,q⟩

theorem anc_lower {A : BMSArray} {i j : Nat} (l : i ≤ j)
    (q : isAncestor A j a b = true) : isAncestor A i a b = true := by
  rcases l.eq_or_lt with rfl|l
  · exact q
  exact isAncestor_of_lt_row l q

theorem Edge.trans (h : Edge M x t a b) (g : Edge M x t b c) : Edge M x t a c := by
  obtain ⟨j,f,p⟩ := h
  obtain ⟨k,e,q⟩ := g
  rcases le_total j.val k.val with l|l
  · exact ⟨_,f,isAncestor_trans p (anc_lower l q)⟩
  exact ⟨_,e,isAncestor_trans (anc_lower l p) q⟩

variable {s : Finset Ordinal}
def sample (s : Finset Ordinal) (j : Fin s.card) := (starts s)[j.val]'(by simp)

theorem sample_lower {j k : Fin s.card} (h0 : 0 ∉ s) (l : sample s j < upper s k) :
    j.val ≤ k.val := by
  have := (start_lt_boundary h0 j (.inr (upper_mem s k))).mp l
  rwa [boundaryIndex_upper, Nat.lt_succ_iff] at this

theorem Edge.at_grid (h : Edge M x t a b) (dom : OuterDomain M x)
    (s0 : 0 ∉ s) (cover : endpoints M x ⊆ s)
    (j : Fin s.card) (low : sample s j ≤ t) :
    isAncestor (bandMatrix M (starts s) x.columns) j.val a b = true := by
  obtain ⟨k,high,q⟩ := h
  rw [ancestor_refines dom.physical.admitted dom.regular.positive
    (by simp [endpoints]) s0 (Finset.Subset.refl _) cover]
  apply anc_lower _ q
  exact (project_le_iff cover j.val k).mpr (sample_lower s0
    ((low.trans_lt high).trans_eq (upper_inclusion cover k).symm))

theorem Edge.exact (h : Edge M x t a b) (j : Fin (endpoints M x).card)
    (low : sample (endpoints M x) j ≤ t) : isAncestor (matrixOf M x) j.val a b = true := by
  obtain ⟨k,high,q⟩ := h
  exact anc_lower (sample_lower (by simp [endpoints]) (low.trans_lt high)) q

theorem sampled_entry (M : HeightModel) {x : Expr} {i : Nat} (l : i < x.columns.length)
    (s : Finset Ordinal) (j : Fin s.card) :
    entry? (bandMatrix M (starts s) x.columns) i j.val =
      some (rows M x.columns[i] (sample s j)) := by
  simp only [entry?,bandMatrix,List.getElem?_map,List.getElem?_eq_getElem l,Option.map_some,
    Option.bind_some,sampled,List.getElem?_map]
  rw [List.getElem?_eq_getElem (show j.val < (starts s).length by simp)]
  rfl

theorem edge_of_grid (dom : OuterDomain M x)
    (s0 : 0 ∉ s) (cover : endpoints M x ⊆ s)
    (j : Fin s.card) (high : t < upper s j)
    (p : isAncestor (bandMatrix M (starts s) x.columns) j.val a b = true) :
    Edge M x t a b := by
  rw [ancestor_refines dom.physical.admitted dom.regular.positive
    (by simp [endpoints]) s0 (Finset.Subset.refl _) cover] at p
  have h : project cover j.val < (endpoints M x).card := by
    obtain ⟨_,_,_,hb,_⟩ := ancestor_entries_lt p
    by_contra! l
    have k : (starts (endpoints M x)).length ≤ project cover j.val := by simpa using l
    simp only [entry?,bandMatrix,List.getElem?_map] at hb
    cases e : x.columns[b]? <;> simp [e,sampled,List.getElem?_map,List.getElem?_eq_none k] at hb
  exact ⟨_,high.trans_le (upper_le_project cover j h),p⟩

end
end TBMS.PTO

