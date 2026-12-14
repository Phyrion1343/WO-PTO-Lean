import OneYTruth.Gap.AuxClassOmega
import OneYTruth.Gap.NameIso

/-! Naming the old part and its height, including the case where
neither is represented by a set of the ground model. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}


namespace Tower
open SetTree (Obj Expr)
variable {A : SetTree.Arithmetic B.test B.sets}
open scoped Classical
noncomputable section
open Thin Reduct

abbrev restriction (M : Obj A → Prop) (i : ℕ) (x y : Subtype M) :=
  SetTree.V A i x.val y.val

structure HeadClass (B : Frame K r m N R O) (A : SetTree.Arithmetic B.test B.sets) where
  M : Obj A → Prop
  formula : Class (B:=B) M
  trans : ∀ x, M x → ∀ y, SetTree.mem y x → M y
  omega : M (SetTree.omega A)
  model : Head.Model (restriction M)

theorem trans_ground (a o : U B A) (x : Obj A) :
    Head.Trans (V a o) (.inl x) ↔ Head.Trans (SetTree.V A) x := by
  constructor
  · exact fun t y l z m => t (.inl y) l (.inl z) m
  intro t y l z m
  obtain ⟨b,e,rfl⟩ := (pure _ _).mp l
  obtain ⟨c,f,rfl⟩ := (pure _ _).mp m
  exact t b e c f

theorem ord_ground (a o : U B A) (x : Obj A) :
    Head.Ord (V a o) (.inl x) ↔ Head.Ord (SetTree.V A) x := by
  refine and_congr (trans_ground a o x) ⟨fun t y l =>
    (trans_ground a o y).mp (t (.inl y) l),?_⟩
  intro t y l
  obtain ⟨b,e,rfl⟩ := (pure _ _).mp l
  exact (trans_ground a o b).mpr (t b e)

namespace HeadClass

variable (L : HeadClass B A)

def carrier := (classObj L.formula).choose

theorem old (x : U B A) :
    mem x L.carrier ↔ ∃ y, L.M y ∧ x = .inl y := (classObj L.formula).choose_spec _

theorem old_iff (x : Obj A) : mem (.inl x) L.carrier ↔ L.M x := by
  simp [old]

def copy (o : U B A) : Subtype L.M ≃ Old (V L.carrier o) :=
  Equiv.ofBijective (fun x => ⟨.inl x.val,(L.old_iff x.val).mpr x.property⟩) (by
    constructor
    · intro x y e
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val e))
    rintro ⟨x,h⟩
    obtain ⟨y,b,rfl⟩ := (L.old _).mp h
    exact ⟨⟨y,b⟩,rfl⟩)

theorem faithful (o : U B A) (x y : Subtype L.M) :
    Mem (restriction L.M) x y ↔ Mem (part (V L.carrier o)) (L.copy o x) (L.copy o y) := Iff.rfl

theorem tag (o : U B A) (x : Subtype L.M) :
    part (V L.carrier o) 7 (L.copy o x) (L.copy o x) → restriction L.M 7 x x :=
  fun e => Sum.inl.inj e

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] (h : Good B S)

theorem ordClass (h : Good B S) : Class (B:=B) (fun z => L.M z ∧ Head.Ord (SetTree.V A) z) :=
  fun t => (L.formula t).and (arithmetic h t.ordinal)

def height (h : Good B S) : U B A := (classObj (L.ordClass h)).choose

theorem ordinals (z : U B A) : mem z (L.height h) ↔
    mem z L.carrier ∧ Head.Ord (V L.carrier (L.height h)) z := by
  rw [show mem z (L.height h) ↔ _ from (classObj (L.ordClass h)).choose_spec z,L.old]
  constructor
  · rintro ⟨x,⟨b,e⟩,rfl⟩
    exact ⟨⟨x,b,rfl⟩,(ord_ground _ _ _).mpr e⟩
  rintro ⟨⟨x,b,rfl⟩,e⟩
  exact ⟨x,⟨b,(ord_ground _ _ _).mp e⟩,rfl⟩

abbrev rel (h : Good B S) := V L.carrier (L.height h)

def head : HeadData (L.rel h) where
  base := basic _ _ h
  carrier := L.carrier
  height := L.height h
  omega := .inl (SetTree.omega A)
  nameA _ := Iff.rfl
  nameHeight _ := Iff.rfl
  nameOmega _ := Iff.rfl
  old _ := Iff.rfl
  trans := by
    intro x l y m
    obtain ⟨z,k,rfl⟩ := (L.old x).mp l
    obtain ⟨u,b,rfl⟩ := (pure _ _).mp m
    exact (L.old_iff _).mpr (L.trans z k u b)
  least := least _ _ h
  numbers _ := Iff.rfl
  shared := (L.old_iff _).mpr L.omega
  ordinals := L.ordinals h
  model := HeadClock.iso_head (L.copy _) (L.faithful _) L.model

#print axioms head
end HeadClass
end
end Tower
end OmegaY.PTO.Gap.Aux
