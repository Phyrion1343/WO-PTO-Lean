import OneYTruth.BareGap.Joined
import OneYTruth.BareGap.NoMap
import OneYTruth.BareGap.Keep

/-! Each live one-digit address splits uniquely into a block number and a position in that block. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Num V} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open BoundedDef
namespace Slot
variable (i j : Slot H 0 b)
noncomputable def lead := (ofLex i.val).1
noncomputable def tail := last H i.val
noncomputable def assemble (n : Num V) (l : cast H n < cast H b) (x : O H) : Slot H 0 b :=
  ⟨toLex (n,toLex fun _ => x),l⟩

theorem rebuild : assemble i.lead i.property i.tail = i := by
  apply Subtype.ext
  apply ofLex.injective
  refine Prod.ext rfl (ofLex.injective ?_)
  funext t
  fin_cases t
  rfl

theorem compare_eq : i = j ↔ i.lead = j.lead ∧ i.tail = j.tail := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rintro ⟨u,v⟩
  apply Subtype.ext
  apply ofLex.injective
  refine Prod.ext u (ofLex.injective ?_)
  funext t
  fin_cases t
  exact v

theorem compare_lt : i < j ↔ cast H i.lead < cast H j.lead ∨
    (i.lead = j.lead ∧ i.tail < j.tail) := by
  letI := numOrder H
  change i.val < j.val ↔ _
  rw [Prod.Lex.lt_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨k,_,l⟩
    fin_cases k
    exact l
  exact fun l => ⟨0,fun _ h => (Fin.not_lt_zero _ h).elim,l⟩

theorem lead_bounded (H : HeadData V) (b : Num V) (t : U) :
    Mem V t b.val ↔ ∃ i : {n : Num V // cast H n < cast H b}, i.val.val = t := by
  constructor
  · intro l
    exact ⟨⟨⟨_,(H.numbers _).mpr (Canonical.omega_sub H _ ((H.numbers _).mp b.property) _ l)⟩,l⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact x.property

theorem some_slot {Y : Type} {Γ : Set (Y → U)} {Q : Y → Slot H 0 b → Prop}
    (d : ∀ {Z : Type} {Δ : Set (Z → U)} (π : Z → Y), (∀ t ∈ Γ, Term Δ (t ∘ π)) →
      ∀ v : Z → Slot H 0 b, Input H Δ (fun z => (v z).val) →
        Def V Δ (fun z => Q (π z) (v z))) :
    Def V Γ (fun y => ∃ i, Q y i) := by
  let a := fun n : {n : Num V // cast H n < cast H b} => n.val.val
  let v := fun z : (Y × {n : Num V // cast H n < cast H b}) × O H =>
    assemble z.1.2.val z.1.2.property z.2
  have l : Def V (up (up Γ a) (digit H)) (fun z => Q z.1.1 (v z)) :=
    d (fun z => z.1.1) (fun t e => ((show Term Γ t from .inl e).fst _).fst _) v
      ⟨(Term.snd Γ a).fst _,fun _ => Term.snd _ _⟩
  refine ((l.ex (digit_bound H)).ex (lead_bounded H b)).congr fun y => ?_
  constructor
  · rintro ⟨n,w,h⟩
    exact ⟨_,h⟩
  rintro ⟨i,h⟩
  exact ⟨⟨i.lead,i.property⟩,i.tail,show Q y (assemble i.lead i.property i.tail) by rw [rebuild]; exact h⟩

#print axioms some_slot
end Slot

end OmegaY.PTO.Gap.Thin.HeadClock.Segment
