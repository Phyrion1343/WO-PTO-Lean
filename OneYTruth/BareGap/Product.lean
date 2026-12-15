import OneYTruth.BareGap.Chart

/-! The chart represents the internal product, with the old height on the left and the finite number of blocks on the right. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Num V} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open Envelope BoundedDef
namespace Chart
variable {S : Names.System (Index H 0) (Symbol H 0)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
    (M : Model H b S P) (q : HeadClock.Model.Query S C)
    (F : Copy C M.head) (h : Envelope.Induct C)
open _root_.OmegaY.PTO.Gap.Thin.HeadClock.Segment.Words (slot slot_inj slot_member slot_lt)

theorem equal (i j : Slot H 0 b) :
    out M (C:=C) i = out M (C:=C) j ↔
    block M F i = block M F j ∧ pos M (C:=C) i = pos M (C:=C) j := by
  have inj : Injective M.base := by
    intro x y e
    exact (base_lt H _).injective (congrArg Subtype.val e)
  simp only [out,block,pos,Sum.inl.injEq,M.idx.injective.eq_iff,
    inj.eq_iff,(slot_inj F).eq_iff]
  exact i.compare_eq j

theorem earlier (i j : Slot H 0 b) :
    Mem (rel M.head C) (out M i) (out M j) ↔
    Thin.Index.Before (rel M.head C) (block M F i) (pos M i) (block M F j) (pos M j) := by
  change Mem P (M.idx i) (M.idx j) ↔ Mem P (slot F i.lead) (slot F j.lead) ∨
    (block M F i = block M F j ∧ Mem P (M.idx (M.base i.tail)) (M.idx (M.base j.tail)))
  have base_lt' : StrictMono M.base := fun _ _ l => base_lt H 0 l
  rw [M.idx_mem,M.idx_mem,← slot_lt,base_lt'.lt_iff_lt,i.compare_lt]
  simp only [block,Sum.inl.injEq,(slot_inj F).eq_iff]

include q h
theorem times : Thin.Index.Times (rel M.head C) (.inl M.head.height) (.inl (slot F b)) (cap C) := by
  have ord : Head.Ord P (slot F b) := by
    have e : M.idx (M.base (cast H b)) = slot F b := M.agree q F _
    rw [← e]
    exact (M.ordinal_iff _).mpr ⟨_,rfl⟩
  refine ⟨(head M.head C h).height_ord,(ord_ground _ _ _).mpr ord,cap_ord _ _,
    chart M q F,?_,?_,?_,?_⟩
  · intro x l
    obtain ⟨j,u⟩ := entries M q F h l
    exact ⟨block M F j,pos M (C:=C) j,out M (C:=C) j,⟨(slot_lt F j.lead b).mp j.property,(M.heights_iff q F _).mpr ⟨_,rfl⟩⟩,
      (below_cap C _).mpr ⟨_,(M.ordinal_iff _).mpr ⟨j,rfl⟩,rfl⟩,u⟩
  · intro x y m
    obtain ⟨z,d,rfl⟩ := (Envelope.pure _ _).mp m.1
    obtain ⟨w,e,rfl⟩ := (Envelope.pure _ _).mp m.2
    obtain ⟨a,rfl,l⟩ := slot_member F (n:=b) d
    obtain ⟨v,rfl⟩ := (M.heights_iff q F _).mp e
    exact ⟨_,row M q F h (Slot.assemble a l v)⟩
  · intro x l
    obtain ⟨u,o,rfl⟩ := (below_cap C _).mp l
    obtain ⟨j,rfl⟩ := (M.ordinal_iff _).mp o
    exact ⟨_,_,row M q F h j⟩
  intro i j r l t u s a
  obtain ⟨v,rfl,rfl,rfl⟩ := decode M q F h l
  obtain ⟨w,rfl,rfl,rfl⟩ := decode M q F h a
  exact ⟨equal M F v w,earlier M F v w⟩

#print axioms times
end Chart

end OmegaY.PTO.Gap.Thin.HeadClock.Segment
