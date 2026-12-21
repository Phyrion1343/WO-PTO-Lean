import OneYTruth.WeakTR.StaticReady

/-! Finite row prices may occur repeatedly at the same pair of columns. Reserve the diagonal for a complete list of these prices. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

theorem diagonal (n : N) :
    ∃ C : Obj A → Obj A, MapDef C ∧ (∀ x, mem (C x) (omega A)) ∧
      ∀ x, mem x (num A n) → C (pair x x) = x := by
  let P (x y : Obj A) := mem y (num A n) ∧ x = pair y y
  let C (x : Obj A) := if h : ∃ y, P x y then h.choose else num A A.raw.zero
  have spec (x y) : C x = y ↔ P x y ∨ (¬(∃ z, P x z) ∧ y = num A A.raw.zero) := by
    unfold C
    split
    · next a =>
      constructor
      · rintro rfl
        exact .inl a.choose_spec
      rintro (⟨_,e⟩|⟨t,_⟩)
      · exact (pair_split (a.choose_spec.2.symm.trans e)).1
      exact (t a).elim
    next a =>
      constructor
      · rintro rfl
        exact .inr ⟨a,rfl⟩
      rintro (p|⟨_,e⟩)
      · exact (a ⟨y,p⟩).elim
      exact e.symm
  refine ⟨C,?_,?_,fun x h => (spec _ _).mpr (.inl ⟨h,rfl⟩)⟩
  · intro X Γ x y k l
    have v : WRel P := by
      intro Y Δ u v r t
      exact (Defined.arithmetic s (t.mem (.const _ _))).and
        (Defined.arithmetic s (r.eq (t.pair t)))
    have a : Defined B Γ (fun i => ∃ z, P (x i) z) := by
      refine exObj s ?_
      intro Y Δ π m z r
      exact v (k.comp (m.ground B)) r
    exact ((v k l).or (a.neg.and (Defined.arithmetic s (l.eq (.const _ _))))).congr
      (fun _ => (spec _ _).symm)
  intro x
  rcases (spec x _).mp rfl with t|⟨_,e⟩
  · exact (omega_ord A).1 _ (full A _) _ t.1
  rw [e]
  exact full _ _

#print axioms diagonal
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
