import OneYTruth.WeakTR.PortZeroCopies

/-! Erase a naked last point without assigning a mark. -/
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

def Erase (p f l u y : Obj A) :=
  ∃ p' f' l', y = Diagram u p' f' l' ∧ Exact (lookup p) u p' ∧
    Exact (lookup f) u f' ∧ Exact (lookup l) u l'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Erase.unique (p : Erase p₀ f t₀ u y) (q : Erase p₀ f t₀ u z) : y = z := by
  obtain ⟨_,_,_,rfl,h,l,c⟩ := p
  obtain ⟨_,_,_,rfl,h',l',c'⟩ := q
  rw [h.unique h',l.unique l',c.unique c']

theorem Result.erase (q : ListAt f u x j (zero A) t) (r : Result p₀ f t₀ u x j t z)
    (o : Preorder (lookup p₀) d) (n : mem u d) : Erase p₀ f t₀ u z := by
  obtain ⟨_,_,_,_,k,_,_,_,rfl,b,y,l⟩ := r.unpack s q
  exact ⟨_,_,_,by rw [zero_size s k],edges_trim s k o n b,words_trim s k y,
    labels_trim s k l⟩

theorem no_empty (o : Preorder (lookup p₀) d) (n : mem u d)
    (v : ∀ z, Erase p₀ f t₀ u z → ¬ Bad K z) :
    ¬ Leads K (Result p₀ f t₀ u x j) f u x j (zero A) := by
  rintro ⟨_,_,q,r,b⟩
  exact v _ (Result.erase s q r o n) b

#print axioms no_empty
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
