import OneYTruth.WeakTR.PortHistorySet

/-! History entries at first issuance and on genuine subsequent steps. -/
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

variable {hist : Obj A}
variable (hs : Histories J K lib base scene hist)
    (st : mem (Diagram e p₁ f' l₁) scene)
    (lim : Le u e) (host₀ : mem v u)
include hs st lim host₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Histories.bounds : mem u hist ∧ mem v hist := by
  have e₀ := (state_data hs.closed (hs.sub _ st)).1
  have t : mem u hist := lim.elim (fun r => hs.closed.trans _ e₀ _ r) (fun q => q.symm ▸ e₀)
  exact ⟨t,hs.closed.trans _ t _ host₀⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Histories.start (cert : J (tag₁ A) y)
    (en : MirrorEnd lib base u v e p₁ f' l₁ y) :
    ∃ z, mem z hist ∧ J (tag₁ A) z ∧ MirrorEnd lib base u v e p₁ f' l₁ z := by
  obtain ⟨a₀,b₀⟩ := hs.bounds st lim host₀
  obtain ⟨z,r,q,k⟩ := hs.select (i:=tag₀ A) (x:=zero A) st hs.closed.empty hs.closed.empty
    a₀ b₀ (.inl ⟨rfl,cert⟩) en
  exact ⟨_,r,(q.resolve_right (fun h => tag₀₁ A h.1)).2,k⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Histories.more (old : mem x hist) (step : K x y)
    (en : MirrorEnd lib base u v e p₁ f' l₁ y) :
    ∃ z, mem z hist ∧ K x z ∧ MirrorEnd lib base u v e p₁ f' l₁ z := by
  obtain ⟨a₀,b₀⟩ := hs.bounds st lim host₀
  have i : mem (tag₁ A) hist := number_mem hs.closed hs.numbers (full _ _)
  obtain ⟨z,r,q,k⟩ := hs.select st i old a₀ b₀ (.inr ⟨rfl,step⟩) en
  exact ⟨_,r,(q.resolve_left (fun h => tag₀₁ A h.1.symm)).2,k⟩

#print axioms Histories.more
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
