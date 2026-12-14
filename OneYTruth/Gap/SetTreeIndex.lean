import OneYTruth.Gap.SetTreeSort
import OneYTruth.Gap.PacketMin

/-! Definable minima and internal coding for the domains of the clock. -/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem

namespace SecondCase
open Thin.HeadClock Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {Γ : Set (X → Model A)} {Δ : Set (Y → Model A)} {Θ : Set (Z → Model A)}
  {I J : Type} {a b : Obj A} {P Q : X → Prop} {p : Data a b}
  {π : Y → X} {ρ : Z → Y} {k n : ℕ}

abbrev Words (A : Arithmetic W D) (I : Type) :=
  ∀ {X : Type}, Set (X → Model A) → (X → I) → Prop

abbrev Link (a b : Obj A) (Γ : Set (X → Model A)) (z : X → Old (rel a b)) :=
  BoundedDef.Term Γ (fun x => (z x).val)

variable {T : Words A I} {S : Words A J}

def encodes (a b : Obj A) (T : Words A I) (c : I → Old (rel a b)) :=
  ∀ {X : Type} {Γ : Set (X → Model A)} {i : X → I} {z : X → Old (rel a b)},
    T Γ i → Link a b Γ z → BoundedDef.Def (rel a b) Γ (fun x => z x = c (i x))

structure Track (a b : Obj A) (I : Type) [LinearOrder I] (T : Words A I) : Prop where
  const : ∀ {X : Type} (Γ : Set (X → Model A)) (i : I), T Γ (fun _ => i)
  comp : ∀ {X Y : Type} {Γ : Set (X → Model A)} {Δ : Set (Y → Model A)}
    {π : Y → X} {i : X → I}, T Γ i → Inc Δ Γ π → T Δ (i ∘ π)
  less : ∀ {X : Type} {Γ : Set (X → Model A)} {i j : X → I}, T Γ i → T Γ j →
    BoundedDef.Def (rel a b) Γ (fun x => i x < j x)
  code : ∃ c : I → Old (rel a b), Injective c ∧ encodes a b T c
  some : ∀ {X : Type} {Γ : Set (X → Model A)} {P : X → I → Prop},
    (∀ {Y : Type} {Δ : Set (Y → Model A)} (π : Y → X), Inc Δ Γ π →
      ∀ i : Y → I, T Δ i → Test Δ (fun y => P (π y) (i y))) →
    Test Γ (fun x => ∃ i, P x i)
  min : ∀ {P : I → Prop}, (∀ {X : Type} {Γ : Set (X → Model A)} (i : X → I),
      T Γ i → Test Γ (fun x => P (i x))) →
    (∃ i, P i) → ∃ i, P i ∧ ∀ j, j < i → ¬P j

theorem code_range {c : I → Model A} {t : Model A}
    (spec : ∀ u, Mem (rel a b) u t ↔ ∃ i, c i = u) :
    ∀ u, mem u t.val ↔ ∃ i, (c i).val = u := by
  intro u
  constructor
  · intro h
    obtain ⟨i,e⟩ := (spec ⟨u,t.property.down h⟩).mp h
    exact ⟨i,congrArg Subtype.val e⟩
  rintro ⟨i,rfl⟩
  exact (spec _).mpr ⟨i,rfl⟩

def single (c : I → Model A) : Words A I := fun Γ i => BoundedDef.Term Γ (c ∘ i)

theorem atomic [LinearOrder I] (c : I → Old (rel a b)) (t : Model A)
    (spec : ∀ u, Mem (rel a b) u t ↔ ∃ i, (c i).val = u)
    (lt : ∀ i j, i < j ↔ Mem (rel a b) (c i).val (c j).val) :
    Track a b I (single (Subtype.val ∘ c)) := by
  have eq : Injective c := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h =>
      lt_irrefl j ((lt j j).mpr (by simpa only [e] using (lt j i).mp h)))
      (le_of_not_gt fun h => lt_irrefl i ((lt i i).mpr (by simpa only [← e] using (lt i j).mp h)))
  have bd := code_range spec
  refine ⟨fun Γ i => BoundedDef.Term.const _,fun l m => m.term l,?_,⟨c,eq,?_⟩,?_,?_⟩
  · intro X Γ i j l r
    exact (BoundedDef.Def.mem l r).congr fun x => (lt _ _).symm
  · intro X Γ i z l r
    exact (BoundedDef.Def.eq r l).congr fun _ => Subtype.val_inj
  · intro X Γ P d
    exact Test.byCode t bd d
  intro P d ex
  obtain ⟨s,q⟩ := (d id (Γ := {Subtype.val ∘ c}) (Or.inl rfl)).separate t
    (fun i => (bd _).mpr ⟨i,rfl⟩)
  have u : Property (fun x => mem x s.val) :=
    fun h => h.mem (Expr.const _ _)
  obtain ⟨v,w⟩ := u.separate t.val
  have f (i) : mem (c i).val.val v ↔ P i :=
    (w _).trans ((and_iff_right ((bd _).mpr ⟨i,rfl⟩)).trans (q _))
  obtain ⟨i,h⟩ := ex
  obtain ⟨x,m,r⟩ := SetTree.regular v ⟨_,(f i).mpr h⟩
  obtain ⟨j,rfl⟩ := (bd _).mp ((w _).mp m).1
  exact ⟨j,(f j).mp m,fun k l g => r _ ((lt k j).mp l) ((f k).mpr g)⟩

theorem numeric (p : Data a b) :
    letI := numOrder p.head
    Track a b (Num (rel a b)) (single Subtype.val) := by
  letI := numOrder p.head
  let c (i : Num (rel a b)) : Old (rel a b) := ⟨i.val,p.head.closed p.head.shared
    ((p.head.numbers _).mp i.property)⟩
  exact atomic c _ (BoundedDef.numbers p.head) (fun _ _ => Iff.rfl)

theorem ordinal (p : Data a b) :
    Track a b (O p.head) (single (Subtype.val ∘ obj p.head)) := by
  refine atomic (obj p.head) p.head.height ?_ (fun _ _ => Iff.rfl)
  intro u
  constructor
  · intro h
    exact ⟨⟨(⟨u,.inl h⟩ : {z : Model A // Mem (rel a b) z p.head.height ∨ z = p.head.height}),h⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact i.property

end SecondCase

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
