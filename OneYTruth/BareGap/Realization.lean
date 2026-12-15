import OneYTruth.BareGap.Product

/-! The endpoint is the union of all the live levels. At the first interior boundary the level is exactly the old universe. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Num V} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open NameEval NameEval.Schedule NameEval.Schedule.Blocks Envelope EarlyTable
open _root_.OmegaY.PTO.Gap.Thin.HeadClock.Segment.Words (slot slot_member slot_next)
namespace Assembly
variable {B : OldDef.Base} {n : ℕ}
    {S : Names.System (Index B.H 0) (Symbol B.H 0)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding B.H P}
    (vl : Constructible Truth.checks (part B.V)) (T : EarlyTable B.H 0 S)
    (M : Model B.H (stop B n) S P) (F : Copy C M.head)
    (e : ∀ x, (F.e x).val = view vl S x)
    (d : NameRead S C) (r : Rows S n) (h : Envelope.Induct C)

theorem numeral (m : ℕ) : Check.NatAt P m (slot F (Schedule.Blocks.digit B m)) := by
  induction m with
  | zero =>
    intro x a
    obtain ⟨j,_,l⟩ := slot_member F (n:=zNum B.H) a
    exact (num_zero B.H j).not_gt l
  | succ m ih => exact ⟨_,ih,slot_next F _⟩

include e T
theorem boundary :
    M.level ⟨_,interior B n⟩ = M.head.carrier := by
  apply Canonical.ext M.head
  intro x
  rw [M.level_show,show (⟨_,interior B n⟩ : Slot B.H 0 (stop B n)).val =
    blockEnd B.H 0 from rfl,T.cut_level vl,← M.head.old]
  constructor
  · rintro ⟨z,rfl⟩
    rw [← e]
    exact (F.e z).property
  intro u
  obtain ⟨z,t⟩ := F.e.surjective ⟨x,u⟩
  exact ⟨z,(e z).symm.trans (congrArg Subtype.val t)⟩

include d r h
theorem open_history : Bare.Strict (rel M.head C) (cap C) (Envelope.log C) (whole C) := by
  have rows := histories vl T M F e d r
  apply Envelope.strict M.head h
  · intro j o
    obtain ⟨i,rfl⟩ := (M.ordinal_iff _).mp o
    obtain ⟨g,_,p⟩ := rows i
    exact ⟨_,_,p⟩
  intro x
  obtain ⟨j,l,m⟩ := M.rows.cover x
  let i : Slot B.H 0 (stop B n) := ⟨j,l⟩
  obtain ⟨g,_,p⟩ := rows i
  exact ⟨_,_,_,p,(M.level_show i _).mpr m⟩

theorem anchored : Bare.Anchor (rel M.head C) (.inl M.head.height) (.inl M.head.carrier)
    (cap C) (Envelope.log C) (whole C) := by
  obtain ⟨g,_,p⟩ := histories vl T M F e d r ⟨_,interior B n⟩
  rw [boundary vl T M F e,M.boundary_height (d.query T.stage) F (interior B n)] at p
  exact .inr (final_row M.head h p)

theorem global : Bare.Global (head M.head C h) (n+2) :=
  ⟨.inl (slot F (stop B n)),cap C,Envelope.log C,whole C,
    ((window M.head C h).toPassage.numeral _ _).mp (numeral M F (n+2)),
    Chart.times M (d.query T.stage) F h,open_history vl T M F e d r h,anchored vl T M F e d r h⟩

#print axioms global
end Assembly

end OmegaY.PTO.Gap.Thin.HeadClock.Segment
