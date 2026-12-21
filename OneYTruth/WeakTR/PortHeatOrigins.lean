import OneYTruth.WeakTR.PortHeatNormal

/-! Separating old horizontal edges from the new edges between successive copies of the root. -/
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


theorem Burn.origins (p : Image h k y v) (o : Ordinary l₀ y) (e : Link W₀ j v w) :
    (∃ i z, RouteAt f l₀ r x y k i j ∧ Link f i y z ∧ Image h k z w) ∨
    (y = x ∧ ∃ k', Register.Later k' k ∧ Image h k' x w) := by
  by_cases ne : y = x
  · subst y
    rcases at_zero (hot.count p) with rfl|nk
    · obtain ⟨_,q⟩ := hot.src.word (hot.member p)
      obtain ⟨a,l,t⟩ := e
      obtain rfl := hot.tab.full.single l (hot.fixed s p q (.inl rfl)).2
      have ed : Link f j x w := ⟨_,q,t⟩
      have low := ((height_place hot.fire.2.2.1 hot.src.words).mp ⟨_,_,q,t⟩).2
      exact .inl ⟨_,_,.below low,ed,hot.map.fixed ((hot.map.eq _ _ _).mp p).1
        (hot.src.prior _ _ _ ed).2⟩
    have m := ((hot.map.eq _ _ _).mp p).1
    obtain ⟨_,l⟩ := precedes (m.up (omega_ord _) hot.map.copies) nk
    obtain ⟨_,q⟩ := hot.map.full (.inl (m.down hot.map.count l.1)) hot.map.first
    obtain ⟨_,t⟩ := plus s hot.ord (member_ord (hot.count p) l.1)
    obtain ⟨_,rfl⟩ := ((hot.head s p l q t).2 _ _).mp e
    exact .inr ⟨rfl,_,l,q⟩
  have rt : ∃ i, RouteAt f l₀ r x y k i j := by
    by_cases cone : Cone f l₀ r x y
    · obtain ⟨_,q⟩ := Slide.total s hot.ord (hot.count p) hot.positive (e.pos hot.tab.words).2
      exact ⟨_,.inl ⟨cone,q⟩⟩
    exact ⟨_,.inr ⟨cone,rfl⟩⟩
  obtain ⟨_,a⟩ := rt
  obtain ⟨_,q,t⟩ := (hot.route_link s p o ne a).mp e
  exact .inl ⟨_,_,a,q,t⟩

theorem Burn.classify (p : Image h k y v) (o : IsOrd j) :
    (Cone f l₀ r x y ∧ Insert r k j) ∨ ∃ i, Retain f l₀ r x y k i j := by
  by_cases cy : Cone f l₀ r x y
  · rcases heat_cover s hot.ord (hot.count p) hot.positive o with t|⟨_,t⟩
    · exact .inl ⟨cy,t⟩
    exact .inr ⟨_,.inl ⟨cy,t⟩⟩
  exact .inr ⟨_,.inr ⟨cy,rfl⟩⟩

variable (rows : LocalRows b d f l₀ homes reds)
include rows

theorem Burn.pivot_high (p : Image h k y v) (hy : mem y homes)
    (cone : Cone f l₀ r x y) : mem b r :=
  (rows.2.1 _ ((rows.at_heat s hot.src (hot.member p) cone hot.fire.2.2.1).mp hy)).2.1.tall
      hot.src.words hot.fire.2.2.1

theorem Burn.low (p : Image h k y v) (hy : mem y homes)
    (l : Le i b) : Retain f l₀ r x y k i i := by
  by_cases cy : Cone f l₀ r x y
  · exact .low (l.up hot.ord (hot.pivot_high s rows p hy cy))
  exact .inr ⟨cy,rfl⟩

theorem Burn.above (p : Image h k y v) (hy : mem y homes)
    (rt : RouteAt f l₀ r x y k i j) : mem b j ↔ mem b i := by
  rcases rt with ⟨cy,r⟩|⟨_,rfl⟩
  · exact r.lower s (hot.count p) (.inl ⟨hot.pivot_high s rows p hy cy,rfl⟩)
  rfl

#print axioms Burn.origins

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
