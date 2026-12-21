import OneYTruth.WeakTR.PortDirectStep

/-! A hidden last-child forest is paid for by a history and the mark of its visible owner. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}


open Register (Ledger Legal Mark Final)

def Bill (J : Class₂ A) (scene g e a x j u : Obj A) : Prop :=
  ∃ f i, Legal J scene f ∧ Final f i x ∧ Mark g e a f j u

namespace Bill
variable (book : Ledger J K scene b g t a e c)
include book

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem issue (w : mem x scene) (q : ¬Bad J x) (v : mem j a) :
    ∃ u, Bill J scene g e a x j u ∧ mem u c := by
  obtain ⟨f,u,h,i,k,l⟩ := book.issue w q v
  exact ⟨u,⟨f,_,h,i,k⟩,l⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem step (h : Bill J scene g e a x j u) (m : J x y)
    (w : mem y scene) (v : mem k a) :
    ∃ z, Bill J scene g e a y k z ∧ mem z u := by
  obtain ⟨f,i,l,p,q⟩ := h
  obtain ⟨h,z,v,h₁,h₂,_,_,h₃,h₄⟩ := book.advance l p q m w v
  exact ⟨v,⟨h,z,h₁,h₂,h₃⟩,h₄⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem exit (h : Bill J scene g e a x j u) (v : mem k a) : mem k u := by
  obtain ⟨_,_,l,_,q⟩ := h
  exact (book.exit l q v).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem bound (h : Bill J scene g e a x j u) : mem u c := by
  obtain ⟨_,_,_,_,q⟩ := h
  exact book.bound q

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem split (h : Bill J scene g e a x j u) (w : mem k j) (v : mem k a) :
    ∃ z, Bill J scene g e a x k z ∧ mem z u := by
  obtain ⟨f,i,l,p,q⟩ := h
  obtain ⟨y,h₁,h₂⟩ := book.split l q w v
  exact ⟨y,⟨f,i,l,p,h₁⟩,h₂⟩
end Bill

#print axioms Bill.issue
#print axioms Bill.step
#print axioms Bill.split

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
