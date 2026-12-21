import OneYTruth.WeakTR.PortRightTrim

/-! Erasure and the external first-row reset leave the same underlying prefix. -/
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
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.erase (p : D u u') (fr : Frozen ht₀ M ι₀ ι₁ u') (tip : Bare d p₀ l₀ u) :
    ∃ z, RightMove (Diagram d p₀ f l₀) z ∧ Erase p₀ f l₀ u z ∧
      NextMatch ht₀ M ι₁ (Trim D u) z := by
  obtain ⟨_,⟨_,_,_,rfl,a,b,c⟩,k⟩ := mt₀.frm.erase s tip.1.1
  have e : Erase p₀ f l₀ u _ := ⟨_,_,_,rfl,a,b,c⟩
  refine ⟨_,⟨k,_,_,_,_,rfl,mt₀.frm,.inr ⟨_,tip,.inl e⟩⟩,e,
    _,_,_,_,rfl,mt₀.trim p fr (Framed.unpack.mp k) a b ?_⟩
  rintro i t l ⟨_,h⟩
  exact ⟨_,c.get.mpr ⟨l,h⟩⟩

theorem Matches.delta (p : D u u') (fr : Frozen ht₀ M ι₀ ι₁ u') (tip : Bare d p₀ l₀ u)
    (reset : ResetAt (tag₂ A) f l₀ u) (m₀ : IsOrd m) :
    ∃ z, RightMove (Diagram d p₀ f l₀) z ∧ Delta p₀ f l₀ u m z ∧
      NextMatch ht₀ M ι₁ (Trim D u) z := by
  obtain ⟨_,⟨_,_,_,rfl,a,b,c⟩,k⟩ := mt₀.frm.delta s tip.1.1 m
  have e : Delta p₀ f l₀ u m _ := ⟨_,_,_,rfl,a,b,c⟩
  exact ⟨_,⟨k,_,_,_,_,rfl,mt₀.frm,.inr ⟨_,tip,.inr (.inr (.inr ⟨reset,_,m₀,e⟩))⟩⟩,
    e,_,_,_,_,rfl,mt₀.trim p fr (Framed.unpack.mp k) a b (fun _ _ q => DeltaLabels.kind c q)⟩

#print axioms Matches.erase
#print axioms Matches.delta

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
