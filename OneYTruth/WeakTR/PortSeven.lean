import OneYTruth.WeakTR.PortEntire

/-! Dichotomy of §3.2. Keep a bad deletion, or keep a true first issuance with its good Y. -/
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

theorem seven (c₀ : Frozen K J b scene top good lib)
    (k : WRel K) (o : Preorder (lookup p₀) d) (r : Rooted (lookup p₀) d)
    (p : Input f d (zero A) u j a t) (v : Result p₀ f t₀ u (zero A) j t y) (bad : Bad K y)
    (w : IsOrd b) (l : Le j b) (i : mem (tag₁ A) j)
    (c : mem f scene) (n : mem t₀ scene) (labels : MapOn (lookup t₀) u) :
    (∃ z, Erase p₀ f t₀ u z ∧ Bad K z) ∨
      ∃ a' h y m h' z, ListAt f u (zero A) j a' h ∧ mem (zero A) a' ∧
        Issued K (Result p₀ f t₀ u (zero A) j) f u (zero A) j h y m h' z ∧
        mem z good ∧ WordAt b (tag₁ A) m b ∧ Candidate b good lib m b (replyA m z) ∧
        Installed p₀ f t₀ u m y z := by
  by_cases e : ∃ z, Erase p₀ f t₀ u z ∧ Bad K z
  · exact .inl e
  have g := no_empty s (j:=j) (x:=zero A) o (p.prior _ _ _ p.pay).1
    (fun z q h => e ⟨z,q,h⟩)
  obtain ⟨h,y,m,h',z,q,b',w',v'⟩ := p.issue s c₀ k v bad g w l i c n labels
  have u₀ := q.installed s p o r
  have pos : ∃ a', ListAt f u (zero A) j a' h ∧ mem (zero A) a' := by
    obtain ⟨_,_,l,_,_,_,_,t,_⟩ := q
    exact ⟨_,l,Le.up (at_zero (member_ord l.ord t.1)).symm l.ord t.1⟩
  obtain ⟨a',d',e'⟩ := pos
  exact .inr ⟨a',h,y,m,h',z,d',e',q,b',w',v',u₀⟩

#print axioms seven
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
