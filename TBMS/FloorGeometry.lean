import TBMS.FloorProbe
import TBMS.FloorComponents
import TBMS.BandsNativeSuccessor
import TBMS.NativeParentAgreement
import TBMS.OuterDomain

/-! From a native source to the fixed-prefix first drop. The arbitrary
ordinal probes used by the floor descent need not be stored row labels. -/
namespace TBMS.Floor

open TBMS.Bands TBMS.Geometry TBMS.Native YesMetaZFC.BMS Relation
noncomputable section

theorem firstCopy_of_spec {M : HeightModel} (adm : Admissible M) (W : Expr) (c : Column) (v : Nat)
    (dom : OuterDomain M (W.snoc (c.snoc v one))) (spec : NativeSuccessorSpec M adm W c v) :
    Nonempty (FirstCopy M W c v) := by
  let l := c.snoc v one
  let x := W.snoc l
  let s := endpoints M x
  let d := spec.data
  let root := W.columns[d.root]'spec.root_lt
  let vb := before (columnVerticals l) c.entries.length
  let β := span M c.entries
  let cut := spec.cuts 0
  have cols : x.columns = W.columns ++ [l] := rfl
  have nlt : W.columns.length < x.columns.length := by simp [cols]
  have rlt := spec.root_lt.trans nlt
  have terminal : x.columns[W.columns.length] = l := by simp [cols]
  have rAt : x.columns[d.root] = root := List.getElem_append_left spec.root_lt
  have hL : l ∈ x.columns := terminal ▸ List.getElem_mem nlt
  have hR : root ∈ x.columns := rAt ▸ List.getElem_mem rlt
  have aL := (dom.storage l hL).admitted
  have aR := (dom.storage root hR).admitted
  have known := present_before M adm x hL aL c.entries.length
  have wh : wordHeight M vb = β := by
    rw [show wordHeight M vb = entryStart M l.entries c.entries.length from
      before_height M l aL _ (by simp [l,Column.entries])]
    simp [β,span,entryStart,l,Column.entries]
  have cutEq : wordHeight M cut = β := spec.root_cut.trans wh
  have idx : (nativeGrid M adm x).index vb = spec.bad := spec.bad_at.symm
  have atBad : (starts s)[spec.bad]'(by simpa [s] using spec.bad_lt) = β := by
    have e := nativeGrid_start_at M adm x vb known (idx ▸ spec.bad_lt)
    simpa only [idx,wh] using e
  have less (j : Fin s.card) (hj : j.val ≤ spec.bad) :
      profile M root.entries ((starts s)[j.val]'(by simp)) <
        profile M l.entries ((starts s)[j.val]'(by simp)) := by
    have ancestor : isAncestor (sourceMatrix M x) j.val d.root W.columns.length = true := by
      rcases hj.eq_or_lt with eqn | lt
      · rw [eqn]; exact direct_parent_isAncestor spec.rootEdge
      · exact isAncestor_of_lt_row lt (direct_parent_isAncestor spec.rootEdge)
    obtain ⟨a,b,ha,hb,lt⟩ := ancestor_entries_lt ancestor
    have ar := source_value M x d.root j.val rlt j.isLt
    have bl := source_value M x W.columns.length j.val nlt j.isLt
    rw [rAt] at ar
    rw [terminal] at bl
    rw [← ar,← bl]
    simpa [value,ha,hb] using lt
  let first := copyColumn root d.offset cut 1
  have copyEq (t : Ordinal) := profile_copyColumn M root d.offset cut 1 aR spec.offset_admitted
    (spec.cut_admitted 0) t
  have drop : Drop M first l β := by
    constructor
    · intro t ht
      have inside : ∃ u ∈ s, t < u := ⟨upper s ⟨spec.bad,spec.bad_lt⟩,upper_mem ..,
        ht.trans (atBad ▸ start_lt_upper s (by simp [s,endpoints]) ⟨_,spec.bad_lt⟩)⟩
      obtain ⟨j,test⟩ := band_probe (s := s) (by simp [s,endpoints]) inside
      have base : (starts s)[j.val]'(by simp) < β := (test β (wh ▸ known.2)).mp ht
      have before : j.val < spec.bad :=
        idx ▸ (nativeGrid_start_lt M adm x vb known j).mp (wh ▸ base)
      have delta := spec.delta j.val j.isLt before
      have offset := probe_profile test hL aL spec.offset_heads
      have last := probe_profile test hL aL (es := l.entries) rfl
      have rt := probe_profile test hR aR (es := root.entries) rfl
      have lt := less j before.le
      change profile M d.offset ((starts s)[j.val]'(by simp)) =
        profile M l.entries ((starts s)[j.val]'(by simp)) -
          profile M root.entries ((starts s)[j.val]'(by simp)) at delta
      change profile M first.entries t = profile M l.entries t
      rw [show profile M first.entries t = _ from copyEq t]
      simp only [cutEq,if_pos ht,Nat.mul_one]
      rw [rt,offset,last,delta]
      omega
    · have lt := less ⟨spec.bad,spec.bad_lt⟩ le_rfl
      rw [atBad] at lt
      change profile M first.entries β < profile M l.entries β
      rw [show profile M first.entries β = _ from copyEq β]
      simpa [cutEq] using lt
  obtain ⟨out,computed⟩ := fs_defined x dom.regular 1
  obtain ⟨tail,shape⟩ := fs_one_first_copy spec.input (List.getElem?_eq_getElem spec.root_lt)
    (cut := cut) (by simpa [cut,d] using (spec.cut_spec 0 (Nat.sub_pos_of_lt spec.root_lt)).1)
    spec.nonempty computed
  exact ⟨⟨first,tail,computed.trans (congrArg some shape),drop⟩⟩

theorem firstCopy_of_outerDomain {M : HeightModel} (adm : Admissible M) (W : Expr) (c : Column)
    (v : Nat) (dom : OuterDomain M (W.snoc (c.snoc v one))) : Nonempty (FirstCopy M W c v) := by
  let x := W.snoc (c.snoc v one)
  have ad : ∀ q ∈ x.columns, Admitted M q.entries := fun q h => (dom.storage q h).admitted
  have first : x.columns ≠ [] → x.columns[0]? = some Column.nil :=
    fun _ => dom.regular.initial_zero (by simp)
  have agree := entryAgreement_of_unit M adm x dom.regular.positive first ad dom.unit
  obtain ⟨spec⟩ := native_successor_spec M adm W c v ad agree dom.unit
  exact firstCopy_of_spec adm W c v dom spec

theorem stageFloors_of_outerDomain {M : HeightModel} {r : Expr} (adm : Admissible M)
    (domain : ∀ x, Below r x → OuterDomain M x) : StageFloors M r where
  stored W c path := (domain _ path).storage c (by simp [Expr.columns])
  copied W c v path := firstCopy_of_outerDomain adm W c v (domain _ path)

theorem rootData_of_outerDomain {M : HeightModel} {r : Expr} (adm : Admissible M)
    (domain : ∀ x, Below r x → OuterDomain M x) (single : SingleZero r) (acc : Acc FiniteStep r) :
    RootComponentData r :=
  floorRootComponentData adm (stageFloors_of_outerDomain adm domain) (domain r .refl).regular single acc

end
end TBMS.Floor
