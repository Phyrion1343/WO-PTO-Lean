import TBMS.FloorLimit

/-! The first copied root at index one is retained; any columns appended
after it are erased by actual zero-index steps. Together with cofinal limit
cuts, this yields the fixed-prefix milestone operation. -/
namespace TBMS.Floor

open TBMS.Bands TBMS.Native Relation
noncomputable section

/-- Read the first copied column directly from the output of the native
successor program, including its physical suffix. -/
theorem fs_one_first_copy {W : Expr} {c root : Column} {v : Nat} {d : SuccessorData}
    {cut : Vertical} {out : Expr}
    (prep : successorData W (c.snoc v one) = some d)
    (getRoot : W.columns[d.root]? = some root)
    (getCut : d.thresholds[d.root]? = some (some cut)) (off : d.offset ≠ [])
    (computed : fs (W.snoc (c.snoc v one)) 1 = some out) :
    ∃ tail : List Column, out = tail.foldl Expr.snoc (W.snoc (copyColumn root d.offset cut 1)) := by
  have eq : fs (W.snoc (c.snoc v one)) 1 = (copiedBlock W d 1).map (List.foldl Expr.snoc W ·) := by
    change expandSuccessor W (c.snoc v one) 1 = _
    simp [expandSuccessor,prep,appendBlocks,appendBlock]
  obtain ⟨cs,hcs,hout⟩ := Option.map_eq_some_iff.mp (eq ▸ computed)
  have before := (List.getElem?_eq_some_iff.mp getRoot).1
  generalize len : W.columns.length - d.root = k
  cases k with
  | zero => omega
  | succ k =>
    rw [copiedBlock,len,List.range_succ_eq_map,List.mapM_cons] at hcs
    obtain ⟨first,hfirst,rest⟩ := Option.bind_eq_some_iff.mp hcs
    have hfirst' : copyColumn root d.offset cut 1 = first := by
      simpa [getRoot,getCut,List.isEmpty_eq_false_iff.mpr off] using hfirst
    subst first
    obtain ⟨tail,_,he⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl : copyColumn root d.offset cut 1 :: tail = cs := Option.some.inj he
    exact ⟨tail,hout.symm⟩

/-- This is a path in the original system, not just a comparison between
synthetic columns. The strict decrease at the bad row is inherited from its
native parent; below that row the sampled subtraction restores the old values. -/
theorem successor_milestone {M : HeightModel} (domain : Expr → Prop)
    (progress : ∀ x, domain x → x ≠ .nil → ∃ y, fs x 0 = some y ∧ domain y)
    {W : Expr} {c root : Column} {v : Nat} {d : SuccessorData}
    {cut : Vertical} {out : Expr}
    (prep : successorData W (c.snoc v one) = some d) (getRoot : W.columns[d.root]? = some root)
    (getCut : d.thresholds[d.root]? = some (some cut)) (off : d.offset ≠ [])
    (computed : fs (W.snoc (c.snoc v one)) 1 = some out) (hout : domain out)
    (hr : Admitted M root.entries) (ho : Admitted M d.offset) (ht : ∀ h ∈ cut, M.admits h)
    (cutAt : wordHeight M cut = span M c.entries)
    (delta : ∀ t < wordHeight M cut,
      rows M root t + profile M d.offset t = rows M (c.snoc v one) t)
    (parentLess : rows M root (wordHeight M cut) < rows M (c.snoc v one) (wordHeight M cut)) :
    ∃ next, domain (W.snoc next) ∧
      TransGen FiniteStep (W.snoc next) (W.snoc (c.snoc v one)) ∧
      Drop M next (c.snoc v one) (span M c.entries) := by
  let next := copyColumn root d.offset cut 1
  obtain ⟨tail,shape⟩ := fs_one_first_copy prep getRoot getCut off computed
  have suffix := erase_suffix domain progress (W.snoc next) tail (shape ▸ hout)
  have hnext := zero_path_closed domain progress suffix (shape ▸ hout)
  have native := erase_suffix_native domain progress (W.snoc next) tail (shape ▸ hout)
  rw [← shape] at native
  have prefixPath := finite_of_nodePath native
  refine ⟨next,hnext,TransGen.tail' prefixPath (.finite _ _ 1 (by simp) computed),?_⟩
  rw [← cutAt]
  constructor
  · intro t h
    have p := profile_copyColumn M root d.offset cut 1 hr ho ht t
    exact p.trans (by simpa [h] using delta t h)
  · have p := profile_copyColumn M root d.offset cut 1 hr ho ht (wordHeight M cut)
    exact p.trans_lt (by simpa using parentLess)

/-- The native ONE terminal is the only remaining local copying input.
A non-ONE terminal supplies its own milestone by actual cofinal refinement.
The empty column has no positive floor to lower. -/
theorem all_milestones {M : HeightModel} (adm : Admissible M) (W : Expr) (D : Column → Prop)
    (stored : ∀ q, D q → StoredColumn M q.entries)
    (closed : ∀ q z, D q → FiniteStep (W.snoc z) (W.snoc q) → D z)
    (copies : ∀ (c : Column) (v : Nat), D (c.snoc v one) → ∃ z, D z ∧
      TransGen FiniteStep (W.snoc z) (W.snoc (c.snoc v one)) ∧
      Drop M z (c.snoc v one) (span M c.entries)) :
    ∀ η q, D q → η < threshold M q 1 →
      ∃ z β, D z ∧ TransGen FiniteStep (W.snoc z) (W.snoc q) ∧ η ≤ β ∧ Drop M z q β := by
  intro η q hq below
  have h := stored q hq
  rw [threshold_one_eq_span M q h] at below
  cases q with
  | nil => exact False.elim (not_lt_zero below)
  | snoc c v ht =>
    have last : (v,ht) ∈ (c.snoc v ht).entries := by simp [Column.entries]
    have hc : M.admits ht := h.admitted _ last
    have hp : 0 < v := h.positive _ last
    have eq : span M (c.snoc v ht).entries = span M c.entries + M.height ht := by
      simp [span,Column.entries,wordHeight_append,wordHeight]
    rw [eq] at below
    by_cases hs : ht = one
    · subst ht
      have ho := (adm.faithful _ adm.one_mem).trans (rank_one _)
      rw [ho] at below
      obtain ⟨z,hz,path,drop⟩ := copies c v hq
      exact ⟨z,_,hz,path,Order.lt_succ_iff.mp below,drop⟩
    · obtain ⟨z,β,after,edge,drop⟩ := limit_milestone adm hc hs W c v hp below
      exact ⟨z,β,closed _ _ hq edge,.single edge,after.le,drop⟩

end
end TBMS.Floor

