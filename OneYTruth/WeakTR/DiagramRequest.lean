import OneYTruth.WeakTR.StrictRay

/-! A single finite request may fix arbitrary old labels, prescribe order, copy edges with variable prices, and ask for cheaper terminal edges. All witnesses are at or below the same local bound. -/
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

def Label (g w x a : Obj A) := (mem a w ∨ a = w) ∧ read g x a

def Total (d g w : Obj A) :=
  ∀ x, mem x d → ∃ a, Label g w x a ∧ ∀ b, Label g w x b → b = a

def Pins (r g w : Obj A) :=
  ∀ x a, read r x a → Label g w x a

def Ordered (r g w : Obj A) :=
  ∀ x y, read r x y → ∃ a b, Label g w x a ∧ Label g w y b ∧ mem a b

def Internal (J : Class₂ A) (r g w : Obj A) :=
  ∀ i x y, read r i (pair x y) →
    ∃ t a b, Label g w i t ∧ Label g w x a ∧ Label g w y b ∧ J b (pair t a)

def Ends (K : Class₂ A) (q r g w : Obj A) :=
  ∀ i x, read r i x → mem i q ∧ ∃ a, Label g w x a ∧ K i a

def Fits (J K : Class₂ A) (q w d f r e t g : Obj A) :=
  Total d g w ∧ Pins f g w ∧ Ordered r g w ∧ Internal J e g w ∧ Ends K q t g w

noncomputable def code (d f r e t : Obj A) := pair (pair d f) (pair r (pair e t))

def check : Query A := fun J K q p w =>
  ∃ d f r e t g, p = code d f r e t ∧ Fits J K q w d f r e t g

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem run (J K : Class₂ A) (q w d f r e t : Obj A) :
    check J K q (code d f r e t) w ↔ ∃ g, Fits J K q w d f r e t g := by
  constructor
  · rintro ⟨d',f',r',e',t',g,h,k⟩
    obtain ⟨u,v⟩ := pair_split h
    obtain ⟨rfl,rfl⟩ := pair_split u
    obtain ⟨rfl,l⟩ := pair_split v
    obtain ⟨rfl,rfl⟩ := pair_split l
    exact ⟨g,k⟩
  exact fun ⟨g,h⟩ => ⟨d,f,r,e,t,g,rfl,h⟩

theorem change_side (a : Interior J K w) (b : SameAt D L i w) (v : check J D i x w) :
    check K L i x w := by
  obtain ⟨d,f,r,e,t,g,h,u,p,k,n,l⟩ := v
  refine ⟨d,f,r,e,t,g,h,u,p,k,?_,?_⟩
  · intro j x y m
    obtain ⟨s,v,z,q,r,t,l⟩ := n _ _ _ m
    exact ⟨s,v,z,q,r,t,(a _ t.1 _).mp l⟩
  intro j x m
  obtain ⟨z,y,p,k⟩ := l _ _ m
  exact ⟨z,y,p,(b _ z _ p.1).mp k⟩

theorem localize (a : Interior J K w) (b : SameAt D L i w) :
    check J D i x w ↔ check K L i x w :=
  ⟨change_side a b,change_side (fun _ p _ => (a _ p _).symm)
    (fun _ p _ t => (b _ p _ t).symm)⟩

end
#print axioms localize
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
