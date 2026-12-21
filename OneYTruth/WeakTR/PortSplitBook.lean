import OneYTruth.WeakTR.PortProjectHeat

/-! Keep the same history for all children of a split and change only the last component of the charge. -/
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


open Register (Mark Ledger)
variable (book : Ledger J K scene base key t top out c)
include book

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem book_unique (p : Mark key out top f i v) (q : Mark key out top f i w) :
    v = w := by
  obtain ⟨_,_,l,r⟩ := p
  obtain ⟨_,_,l',r'⟩ := q
  obtain rfl := book.kb.pos.domain.single l l'
  exact book.scale.single _ _ _ _ r r'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Receipt.uniform (marks : MarkedBy d' l₁ top)
    (q : mem j d') (p : MarkAt l₁ j m)
    (old : Receipt J D scene key out top p₀ i j d' p₁ f' l₁ m n₀) :
    ∃ h, ∀ k, mem k m → ∃ r, Mark key out top h k r ∧ mem r n₀ ∧
      Receipt J D scene key out top p₀ i j d' p₁ f' l₁ k r := by
  have small := fun k (b : mem k m) => marks.1.1 _ (marks.2.2 _ _ q p) k b
  rcases old with ⟨rfl,z⟩|⟨_,pack,⟨h,_,l,q,t⟩⟩
  · exact ⟨zero A,fun k b => ⟨k,book.clear (small k b),b,.inl ⟨rfl,z⟩⟩⟩
  refine ⟨h,?_⟩
  intro k b
  obtain ⟨_,r,a⟩ := book.split l t b (small _ b)
  exact ⟨_,r,a,.inr ⟨_,pack,h,_,l,q,r⟩⟩

omit book in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem same_mark (p : Total l₀ d) (q : MarkAt l₀ i m) (r : MarkAt l₀ i n₀) : m = n₀ := by
  obtain ⟨_,t⟩ := q
  obtain ⟨_,u⟩ := r
  exact (pair_split (p.single t u)).2

#print axioms Receipt.uniform

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
