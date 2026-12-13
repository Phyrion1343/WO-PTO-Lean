import TBMS.BandsRunSamples
import TBMS.BandsCopyMonotone

/-! The native merge also preserves the order of the *stored* widths at
equal coefficients. This is needed when an expanded expression itself
becomes a height at a later recursive stage. -/
namespace TBMS.Bands
open TBMS.Native TBMS.Geometry
noncomputable section

theorem NativeSuccessorSpec.copy_ordered {M : HeightModel} {adm : Admissible M}
    {pre : Expr} {c : Column} {v : Nat} (cert : NativeSuccessorSpec M adm pre c v)
    (stored : ∀ d ∈ (pre.snoc (c.snoc v one)).columns, StoredColumn M d.entries)
    (unit : ∀ j, UnitRow (sourceMatrix M (pre.snoc (c.snoc v one))) j)
    (i : Nat) (hi : i < pre.columns.length - cert.data.root) (w : Nat) (hw : 0 < w) :
    let source := pre.columns[cert.data.root+i]'(by omega)
    (copyColumn source cert.data.offset (cert.cuts i) w).entries.Pairwise
      (fun a b => b.1 < a.1 ∨ b.1 = a.1 ∧ M.height b.2 ≤ M.height a.2) := by
  intro source
  let last := c.snoc v one
  let x := pre.snoc last
  let s := endpoints M x
  let P := Allowed M x
  let cut := cert.cuts i
  let out := (copyColumn source cert.data.offset cut w).entries
  have sourceIn : source ∈ x.columns := List.mem_append_left _ (List.getElem_mem ..)
  have lastIn : last ∈ x.columns := by simp [x,Expr.columns]
  have old := stored source sourceIn
  have lastOld := stored last lastIn
  have heads : ∀ d ∈ x.columns, Admitted M d.entries := fun d hd => (stored d hd).admitted
  have marker := original_marked sourceIn old.admitted
  have terminalMark := original_marked lastIn lastOld.admitted
  have offsetMark : Marked M P 0 (cert.data.offset.map Prod.snd) := cert.offset_heads ▸ terminalMark
  have cutOk := (cert.cut_spec i hi).2
  have cutMark := grid_word_marked adm heads cutOk
  obtain ⟨newAd,newMark⟩ := copy_marked M P source cert.data.offset cut w old.admitted
    cert.offset_admitted (cert.cut_admitted i) marker offsetMark cutMark
  have zero : P 0 := Or.inl rfl
  apply stored_order_of_consecutive M out
  intro p a b tail cols
  let start := wordHeight M (p.map Prod.snd)
  let t := start + M.height a.2
  let z := t + M.height b.2
  change Admitted M out at newAd
  change Marked M P 0 (out.map Prod.snd) at newMark
  have mpa : Marked M P 0 ((p ++ a::b::tail).map Prod.snd) := cols ▸ newMark
  have ap := adm.positive a.2 (newAd a (by rw [cols];simp))
  have bp := adm.positive b.2 (newAd b (by rw [cols];simp))
  have lta : start < t := by simpa [t] using add_lt_add_right ap start
  have ltb : t < z := by simpa [z] using add_lt_add_right bp t
  have cutsMarked := mpa
  rw [List.map_append,marked_append] at cutsMarked
  have ends : P t ∧ P z := by
    have after := cutsMarked.2
    change Marked M P (0 + start) (a.2 :: b.2 :: tail.map Prod.snd) at after
    rw [zero_add] at after
    exact ⟨after.1,after.2.1⟩
  obtain ⟨lo,up,indexLt,upTime,gap⟩ := grid_preceding (s:=s) (by simp [s,endpoints])
    (ends.1.resolve_left (ne_of_gt (zero_le.trans_lt lta)))
    (ends.2.resolve_left (ne_of_gt (zero_le.trans_lt ltb))) ltb
  let u := (starts s)[lo.val]'(by simp)
  change Preceding P u t at gap
  have belowValue : profile M out u = a.1 := by
    rw [cols]
    exact profile_split_left zero gap p a (b::tail) ap mpa rfl
  have aboveValue : profile M out t = b.1 := by
    rw [cols,show t = wordHeight M (p.map Prod.snd) + M.height a.2 from rfl,profile_split_right]
    change (if 0 < M.height b.2 then _ else _) = _
    rw [if_pos bp]
  obtain ⟨mono,fixed⟩ := cert.copy_profile_mono heads unit i hi w hw lo up indexLt
  change profile M out ((starts s)[up.val]'(by simp)) ≤ profile M out u at mono
  rw [upTime,aboveValue,belowValue] at mono
  rcases mono.lt_or_eq with less | eq
  · exact .inl less
  refine .inr ⟨eq,?_⟩
  by_contra! tall
  have copiedEqual : profile M out ((starts s)[up.val]'(by simp)) = profile M out u := by
    rw [upTime,aboveValue,belowValue,eq]
  obtain ⟨constant,active⟩ := fixed copiedEqual
  change profile M source.entries ((starts s)[up.val]'(by simp)) = profile M source.entries u at constant
  rw [upTime] at constant
  have boundary : RunBoundary M (M.height a.2) (M.height b.2) t 0 (out.map Prod.snd) := by
    rw [cols]
    exact runBoundary_intro M _ _ _ 0 p a _ (by simp [t,start]) rfl le_rfl
  rcases runBoundary_copy M source cert.data.offset cut w old.admitted cert.offset_admitted
    (cert.cut_admitted i) _ _ t boundary with donor | ⟨inside,term | mask⟩
  · exact (ne_of_lt (runBoundary_sample_drop zero gap adm.positive marker old tall donor)) constant
  · rw [cert.offset_heads] at term
    have same := (active (gap.1.trans_le inside)).2
    change profile M last.entries ((starts s)[up.val]'(by simp)) = profile M last.entries u at same
    rw [upTime] at same
    exact (ne_of_lt (runBoundary_sample_drop zero gap adm.positive terminalMark lastOld tall term)) same
  · have ending := mask.canonical_end tall cutOk.1.2
    rw [zero_add] at ending
    have never := (active (gap.1.trans_le inside)).1
    change (starts s)[up.val]'(by simp) < wordHeight M cut at never
    rw [upTime,ending] at never
    exact lt_irrefl _ never

end
end TBMS.Bands
