import OneYTruth.WeakTR.PortHeatRoute

/-! Tracing the old parent chain through a raised copy, including the horizontal path back to the original root. -/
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


theorem Burn.route_link (p : Image h k y v) (ord : Ordinary l₀ y) (ne : y ≠ x)
    (route : RouteAt f l₀ r x y k i j) :
    Link W₀ j v w ↔ ∃ z, Link f i y z ∧ Image h k z w := by
  rcases route with ⟨h,q⟩|⟨n,rfl⟩
  · exact hot.raise_link s p (.inl ⟨h,ne⟩) q
  exact hot.mirror s p (off_cone hot.src ord n) ne _ _

theorem Burn.initial_link (edge : Link f i x z) : Link W₀ i x z := by
  obtain ⟨w,a,t⟩ := edge
  exact ⟨w,(hot.fixed s (hot.map.original s hot.map.first) a (.inl rfl)).2,t⟩

theorem Burn.advance (p : Image h k y v) (ord : Ordinary l₀ y)
    (edge : Link f i y z) (route : RouteAt f l₀ r x y k i j) (q : Image h k z w) :
    Trace (Link W₀ j) v w := by
  by_cases ne : y = x
  · subst y
    obtain ⟨o,_,sz,l⟩ := hot.fire.2.2.1
    have ir := Le.up (HasPlace.link edge hot.src.words sz).2 o l.1
    obtain rfl := route.low o ir
    obtain rfl := hot.map.single _ q (hot.map.fixed ((hot.map.eq _ _ _).mp p).1
      (hot.src.prior _ _ _ edge).2)
    exact (hot.head_path s p (hot.map.original s hot.map.first) (at_zero (hot.count p)).symm
      (sum_zero s hot.ord) (edge.pos hot.src.words).1 (.inl ir)).trans
        (.edge (hot.initial_link s edge))
  exact .edge ((hot.route_link s p ord ne route).mpr ⟨_,edge,q⟩)

theorem Burn.path (p : Image h k y v) (ord : Ordinary l₀ y)
    (t : Trace (Link f i) y z) (route : RouteAt f l₀ r x y k i j) (q : Image h k z w) :
    Trace (Link W₀ j) v w ∧ Ordinary l₀ z ∧ RouteAt f l₀ r x z k i j := by
  let P z := Ordinary l₀ z ∧ RouteAt f l₀ r x z k i j ∧
    ∃ w, Image h k z w ∧ Trace (Link W₀ j) v w
  have low : Wide P := by
    intro X Γ z a
    refine (ordinary_def s (.const _ _) a).and ((routeAt_low s (.const _ _) (.const _ _)
      (.const _ _) (.const _ _) a (.const _ _) (.const _ _) (.const _ _)).and (exObj s ?_))
    intro Y Δ π m w b
    exact (image_low s h k (a.comp (m.ground B)) b).and
      (trace_link_def s (.const _ _) (.const _ _) (.const _ _) b)
  have r : P z := by
    refine t.induct s (S:=P) (hot.src.inside i) (hot.member p) low
      ⟨ord,route,_,p,.refl _ _⟩ ?_
    rintro a b _ e ⟨o,h,_,u,t⟩
    obtain ⟨_,l⟩ := hot.map.full ((hot.map.eq _ _ _).mp u).1
      (hot.map.ord.1 _ ((hot.map.eq _ _ _).mp u).2.1 _ (hot.src.prior _ _ _ e).2)
    exact ⟨hot.src.targets.target e,RouteAt.along hot.src hot.fire o e h,_,l,
      t.trans (hot.advance s u o e h l)⟩
  obtain ⟨o,h,_,a,b⟩ := r
  exact ⟨hot.map.single _ a q ▸ b,o,h⟩

#print axioms Burn.path

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
