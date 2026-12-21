import OneYTruth.WeakTR.PortRightPayment

/-! Section 7.1. Identify the exact cut, including the external reset at b, in every matched history. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

def CutAtTip (M : ℕ) (ι : N) (D : Class₂ A) (d p f l u : Obj A) :=
  (∃ i y c, D i y ∧ Firing d p f l u i c ∧ Payment M ι (tag₁ A) (zero A) y) ∨
  (∃ i y r, D i y ∧ CanPay f l u r ∧ Link f r u i ∧ Payment M ι (zero A) r y) ∨
  (ResetAt (tag₂ A) f l u ∧ Payment M ι (zero A) (tag₁ A) (slot A 3))

variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.cut (q : D u x) (tip : Register.Later x (width ht₀ A M ι₀))
    (bare : Bare d p₀ l₀ u) : CutAtTip M ι₀ D d p₀ f l₀ u := by
  rcases mt₀.end_cases q with k|⟨_,_,p,st,can,h⟩
  · obtain ⟨_,_,fire,sz,_⟩ := mt₀.carrier s bare k
    obtain ⟨_,t,v⟩ := mt₀.carrier_tip q sz k
    obtain ⟨_,u',e⟩ := mt₀.at_real q (fire.payment mt₀.frm)
    exact .inl ⟨_,_,_,u',fire,carrier_root ht₀ tip e t v⟩
  rcases h with ⟨_,_,l,b,e⟩|⟨rfl,e,l⟩
  · exact .inr (.inl ⟨_,_,_,b,can,l,ordinary_root ht₀ tip e p st⟩)
  exact .inr (.inr ⟨.inl ⟨Ne.symm (tag₁₂ A),l⟩,ordinary_root ht₀ tip e p st⟩)

#print axioms Matches.cut

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
