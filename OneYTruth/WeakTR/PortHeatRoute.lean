import OneYTruth.WeakTR.PortHeatRoot

/-! At or above the pivot an ordinary edge never crosses the boundary of the cone. A lower row keeps its coordinate on both sides. -/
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


omit hot
def RouteAt (f l r x y k i j : Obj A) :=
  (Cone f l r x y ∧ Slide r k i j) ∨ (¬Cone f l r x y ∧ i = j)

theorem routeAt_low (f₀ : Shown B Γ p) (l₀ : Shown B Γ q) (r₀ : Shown B Γ l) (x₀ : Shown B Γ α) (y₀ : Shown B Γ β) (k₀ : Shown B Γ γ) (i₀ : Shown B Γ δ) (j₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => RouteAt (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.or (Defined.and (cone_def s f₀ l₀ r₀ x₀ y₀)
      (Defined.or (shiftRow_low s r₀ k₀ i₀ j₀)
        (Defined.and (Defined.arithmetic s (i₀.eq r₀))
          (insert_low s r₀ k₀ j₀))))
    (Defined.and ((cone_def s f₀ l₀ r₀ x₀ y₀)).neg
      (Defined.arithmetic s (i₀.eq j₀))))


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RouteAt.below (l : mem i r) : RouteAt f l₀ r x y k i i := by
  by_cases h : Cone f l₀ r x y
  · exact .inl ⟨h,.inl (.inl ⟨l,rfl⟩)⟩
  exact .inr ⟨h,rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RouteAt.low (v : RouteAt f l₀ r x y k i j) (o : IsOrd r)
    (l : mem i r) : i = j := by
  rcases v with ⟨_,t⟩|⟨_,t⟩
  · exact t.below o l
  exact t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem off_cone (src : Frame d p₀ f l₀) (ord : Ordinary l₀ y) (p : ¬Cone f l₀ r x y) :
    ¬Warm f l₀ r x y := by
  rintro (⟨q,_⟩|⟨q,_⟩)
  · exact p q
  exact ord.off_chip src.data.single q rfl

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem heat_boundary (src : Frame d p₀ f l₀) (fire : Firing d p₀ f l₀ u x r)
    (ord : Ordinary l₀ y) (edge : Link f i y z) (l : Le r i) :
    Cone f l₀ r x y ↔ Cone f l₀ r x z := by
  refine ⟨?_,fire.2.2.2.2 _ _ _ ord l edge⟩
  intro cp
  have ne : y ≠ x := by
    rintro rfl
    obtain ⟨o,_,sz,q⟩ := fire.2.2.1
    exact opposite (member_ord o q.1)
      (l.chain (HasPlace.link edge src.words sz).2 (member_ord o q.1)) q.1
  obtain ⟨_,w,t⟩ := edge
  obtain ⟨_,e,b⟩ := (fire.2.2.2.1 _ cp).2 ne _ _ _ w t l
  exact (pair_split e).2.symm ▸ b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem RouteAt.along (src : Frame d p₀ f l₀) (fire : Firing d p₀ f l₀ u x r)
    (ord : Ordinary l₀ y) (edge : Link f i y z) (p : RouteAt f l₀ r x y k i j) :
    RouteAt f l₀ r x z k i j := by
  rcases SetTree.Build.compare _ _ (edge.pos src.words).2 fire.2.2.1.1 with l|l
  · rw [← p.low fire.2.2.1.1 l]
    exact .below l
  have eq := heat_boundary src fire ord edge (l.symm.imp id Eq.symm)
  exact p.imp (fun h => ⟨eq.mp h.1,h.2⟩) (fun h => ⟨fun n => h.1 (eq.mpr n),h.2⟩)

#print axioms RouteAt.along

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
