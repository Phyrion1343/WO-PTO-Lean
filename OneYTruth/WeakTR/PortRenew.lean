import OneYTruth.WeakTR.PortLiveCuts

/-! At a later payment to the old root select a fresh complete Y and pay for exactly the live name interval. The current state and endpoint are fixed throughout this selection. -/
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
    (p₀' : Live g x r m k) (n₀' : Part f j m k (privateName t r))
    (w₀ : WordAt b d r e) (u₀ : Le d m) (k₀ : Le k e)
include c₀ a₀ p₀' n₀' w₀ u₀ k₀

theorem renew (p : HasWords W₀ d₀) (g₀ : lookup W₀ u g) (h : Address g j x)
    (v : WRel K) (q : WRel D) (bad : Leads K D W₀ u x j a)
    (del : ¬ Leads K D W₀ u x j (zero A))
    (realize : ∀ n l, ListAt W₀ u x j n l → ∃ y, D l y ∧ mem y scene) :
    ∃ h y r' h' z, Issued K D W₀ u x j h y r' h' z ∧ mem z good ∧ Le m r' ∧
      Read f j m (installed t (replyA r' z)) ∧ Answer b d r e m r' b := by
  have o := k₀.ord w₀.right
  have l := n₀'.2.2.chain k₀ w₀.right
  have u₁ := first_le (member_ord (l.ord w₀.right) n₀'.2.1) p₀'.1
  have j₀ := u₁.up (l.ord w₀.right) n₀'.2.1
  obtain ⟨l',y,r',h',z,b₁,t₀,_⟩ := issue_first s c₀ v q bad del w₀.1
    (l.chain w₀.2.2.2.2 w₀.1) j₀ realize
  have cut : CutAt W₀ u x j r' := by
    obtain ⟨_,_,_,_,_,_,r,_⟩ := b₁
    exact r
  have r₀ := p₀'.no_cross o n₀'.2 cut p g₀
  have n := p₀'.name n₀'.2 h
  obtain ⟨v',c,_⟩ := clip_exists w₀.pivot (l.ord w₀.right) (.inl n₀'.2.1)
  obtain ⟨a,v⟩ := b₁.lookup_root c₀ w₀ ⟨u₀,n₀'.2.1,l,c⟩ n r₀ a₀ t₀
  exact ⟨_,_,_,_,_,b₁,t₀,r₀,⟨_,_,_,_,_,n₀',c,a,rfl⟩,v⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem renew_star (q : External J g j i y) (h : AtPos g j (star A)) (y₀ : mem y scene) :
    ∃ v, Read f j m (installed t (replyB v i y)) ∧
      (∀ a, Span m i a → (Le a v ↔ Le a r)) ∧ Answer b d r e m v i := by
  have l := n₀'.2.2.chain k₀ w₀.right
  have r := p₀'.dummy n₀'.2 h
  obtain ⟨v',c,_⟩ := clip_exists w₀.pivot (l.ord w₀.right) (.inl n₀'.2.1)
  obtain ⟨_,z,v,h⟩ := pay_star c₀ a₀ w₀ ⟨u₀,n₀'.2.1,l,c⟩ r (p₀'.external q)
    q.2.2.1 y₀ q.2.2.2.2
  exact ⟨_,⟨_,_,_,_,_,n₀',c,z,rfl⟩,v,h⟩

#print axioms renew
#print axioms renew_star
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
