import OneYTruth.WeakTR.PortOldNames

/-! Payment on an actual retained R or star. Each lookup is performed exactly once at the actual J, including limit J. The result carries the complete new Y. -/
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

variable (c₀ : Frozen K J b scene top good lib) (a₀ : Archive b good lib t)
    (w₀ : WordAt b d r e) (r₀ : Represents x r d e g)
    (q₀ : Part f j m k (privateName t r)) (u₀ : Le d m) (v₀' : Le k e)
include c₀ a₀ w₀ r₀ q₀ u₀ v₀'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem old_root_answer (z₀ : mem z good)
    (p : Issued K D W₀ u x j W₁ y r' W₂ z) (l : Le m r') (h : Address g j x) :
    Read f j m (installed t (replyA r' z)) ∧ Answer b d r e m r' b := by
  have b₀ := q₀.2.2.chain v₀' w₀.right
  have o := b₀.ord w₀.right
  have q : Span d e j := ⟨u₀.up o q₀.2.1,b₀⟩
  have n : Le j r := by
    rcases (r₀ _ q _).mp h with g|⟨_,g⟩
    · exact g.1
    exact (tag₀₂ A (pair_split g).1).elim
  obtain ⟨v,c,_⟩ := clip_exists w₀.pivot o (.inl q₀.2.1)
  obtain ⟨g,y⟩ := p.lookup_root c₀ w₀ ⟨u₀,q₀.2.1,b₀,c⟩ n l a₀ z₀
  exact ⟨⟨_,_,_,_,_,q₀,c,g,rfl⟩,y⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem old_star_answer (h : AtPos g j (star A)) (l : Le m i) (p : mem i j)
    (e₀ : mem z scene) (n : J i z) :
    ∃ v, Read f j m (installed t (replyB v i z)) ∧
      (∀ a, Span m i a → (Le a v ↔ Le a r)) ∧ Answer b d r e m v i := by
  have b₀ := q₀.2.2.chain v₀' w₀.right
  have o := b₀.ord w₀.right
  have q : Span d e j := ⟨u₀.up o q₀.2.1,b₀⟩
  have y : mem r j := by
    rcases (r₀ _ q _).mp h with ⟨_,g⟩|g
    · exact (tag₀₂ A (pair_split g).1.symm).elim
    exact g.1
  obtain ⟨v,c,_⟩ := clip_exists w₀.pivot o (.inl q₀.2.1)
  obtain ⟨a,u,h,l⟩ := pay_star c₀ a₀ w₀ ⟨u₀,q₀.2.1,b₀,c⟩ y l p e₀ n
  exact ⟨_,⟨_,_,_,_,_,q₀,c,u,rfl⟩,h,l⟩

#print axioms old_root_answer
#print axioms old_star_answer
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
