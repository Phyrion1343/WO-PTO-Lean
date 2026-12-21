import OneYTruth.WeakTR.PortHeatBlueLetters

/-! Raising the links of a chip preserves its owner's address. -/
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

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot


theorem Burn.hot_owned (p : Image h k y v) (l : Warm f l₀ r x y) (old : SizeAt f y i)
    (sz : SizeAt W₀ v j) (own : Owned f y z i) (q : Image h k z w) : Owned W₀ v w j := by
  have rise := hot.heated s p l old sz
  intro a e
  constructor
  · intro b
    obtain ⟨t,r₀⟩ := Slide.total s hot.ord (hot.count p) hot.positive (Link.pos hot.tab.words b).2
    obtain ⟨z',t₀,h₀⟩ := (hot.raise_link s p l r₀).mp b
    obtain ⟨m,rfl⟩ := (own _ _).mp t₀
    exact ⟨(r₀.in_port s (hot.count p) hot.positive rise).mpr m,hot.map.single _ h₀ q⟩
  rintro ⟨m,rfl⟩
  obtain ⟨t,r₀⟩ := Slide.total s hot.ord (hot.count p) hot.positive (Le.ord m.2 sz.choose_spec.2.finish)
  exact (hot.raise_link s p l r₀).mpr ⟨_,(own _ _).mpr
    ⟨(r₀.in_port s (hot.count p) hot.positive rise).mp m,rfl⟩,q⟩

theorem Burn.chip (p : Image h k y v) (q : Image h k z w) (bel : Belongs (lookup p₀) l₀ y z)
    (ht : HeightAt f z i) (old : SizeAt f y i) (own : Owned f y z i) :
    ∃ j, HeightAt W₀ w j ∧ SizeAt W₀ v j ∧ Owned W₀ v w j := by
  have test := Warm.chip_iff s hot.src hot.fire (hot.member p) bel
  by_cases a : Warm f l₀ r x y
  · obtain ⟨_,sz⟩ := hot.new_size s p
    exact ⟨_,hot.height s q (.inl bel.owner) ht (.inl ⟨test.mp a,hot.heated s p a old sz⟩),
      sz,hot.hot_owned s p a old sz own q⟩
  have ne := hot.fire.root.1.off_chip hot.src.data.single bel.chip
  exact ⟨_,hot.height s q (.inl bel.owner) ht (.inr ⟨mt test.mpr a,rfl⟩),
    (hot.cold_size s p a ne).mpr old,(hot.mirror s p a ne).owned (hot.map.single _) own q⟩

#print axioms Burn.chip

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
