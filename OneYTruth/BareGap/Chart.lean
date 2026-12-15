import OneYTruth.BareGap.Factors

/-! The graph of the lexicographic chart is represented by a single definable class. -/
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

def graph (x : S.Obj) := ∃ j : Slot H 0 b,
  Thin.Index.Triple P x (slot F j.lead) (M.idx (M.base j.tail)) (M.idx j)

theorem coded_triple {Y : Type} {Γ : Set (Y → U)} {t a u v : Y → S.Obj}
    (d : C.Computed Γ t) (l : C.Computed Γ a) (r : C.Computed Γ u) (w : C.Computed Γ v) :
    Def V Γ (fun x => Thin.Index.Triple P (t x) (a x) (u x) (v x)) :=
  Coding.Computed.ex (C:=C)
    (P:=fun x z => Graph.Pair P z (a x) (u x) ∧ Graph.Pair P (t x) z (v x))
    ((coded_pair (Coding.Computed.new C Γ) (l.fst _) (r.fst _)).and
      (coded_pair (d.fst _) (Coding.Computed.new C Γ) (w.fst _)))

include q
theorem readable : C.Unary (graph M F) := by
  refine Coding.Unary.old ?_
  intro X Γ t d
  refine Slot.some_slot (Q:=fun x (j : Slot H 0 b) =>
    Thin.Index.Triple P (t x) (slot F j.lead) (M.idx (M.base j.tail)) (M.idx j)) ?_
  intro Y Δ π m j a
  exact coded_triple (d.comp π m)
    (F.num_read (i:=fun y => (j y).lead) a.first)
    (M.base_read q (i:=fun y => (j y).tail) (a.rest (Fin.last 0)))
    (M.ord_query (i:=j) q a)

noncomputable def chart := (classObj (C:=C) (readable M q F)).choose

noncomputable def block (j : Slot H 0 b) : Space C := .inl (slot F j.lead)
noncomputable def pos (j : Slot H 0 b) : Space C := .inl (M.idx (M.base j.tail))
noncomputable def out (j : Slot H 0 b) : Space C := .inl (M.idx j)

include h
theorem entries {x : Space C} (l : Envelope.mem x (chart M q F)) :
    ∃ j, Thin.Index.Triple (rel M.head C) x (block M F j) (pos M (C:=C) j) (out M (C:=C) j) := by
  obtain ⟨z,⟨j,t,p,u⟩,rfl⟩ := ((classObj (C:=C) (readable M q F)).choose_spec x).mp l
  let R := (window M.head C h).toPassage
  exact ⟨j,.inl t,(R.pair _ _ _).mp p,(R.pair _ _ _).mp u⟩

theorem row (j : Slot H 0 b) :
    Thin.Index.Row (rel M.head C) (chart M q F)
      (block M F j) (pos M (C:=C) j) (out M (C:=C) j) := by
  obtain ⟨t,l⟩ := Levels.History.pair_exists M.head (slot F j.lead) (M.idx (M.base j.tail))
  obtain ⟨u,r⟩ := Levels.History.pair_exists M.head t (M.idx j)
  let D := (window M.head C h).toPassage
  exact ⟨.inl u,((classObj (C:=C) (readable M q F)).choose_spec _).mpr
    ⟨u,⟨j,t,l,r⟩,rfl⟩,.inl t,(D.pair _ _ _).mp l,(D.pair _ _ _).mp r⟩

theorem decode {x y z : Space C}
    (a : Thin.Index.Row (rel M.head C) (chart M q F) x y z) :
    ∃ j, x = block M F j ∧ y = pos M (C:=C) j ∧ z = out M (C:=C) j := by
  obtain ⟨p,l,t⟩ := a
  obtain ⟨j,r⟩ := entries M q F h l
  exact ⟨j,t.injective r⟩

#print axioms decode
end Chart

end OmegaY.PTO.Gap.Thin.HeadClock.Segment
