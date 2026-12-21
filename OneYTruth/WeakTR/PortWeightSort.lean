import OneYTruth.WeakTR.PortWeightLeast

/-! §5.1, (8). Sort marked children by decreasing exponent with the old column as a tie breaker. -/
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

structure Terms (C₀ : Class₂ A) (d T : Obj A) : Prop where
  valid : Valid C₀ d T
  finite : IsFinite d
  exactDom : ∀ i, mem i d ↔ ∃ j, C₀ i j
  columns : ∀ i, mem i d → IsOrd i
  ord : IsOrd T

def AheadOf (C₀ : Class₂ A) (i j : Obj A) :=
  ∃ x y, C₀ i x ∧ C₀ j y ∧ (mem y x ∨ (x = y ∧ mem i j))

theorem aheadOf_low (c : WRel C₀) (i₀ : Shown B Γ p) (j₀ : Shown B Γ q) :
    Defined B Γ (fun τ => AheadOf C₀ (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (c (i₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
      (Defined.and (c (j₀.comp ((m1.trans m2).ground B)) h2)
      (Defined.or (Defined.arithmetic s (h2.mem (h1.comp (m2.ground B))))
        (Defined.and (Defined.arithmetic s ((h1.comp (m2.ground B)).eq h2))
          (Defined.arithmetic s ((i₀.comp ((m1.trans m2).ground B)).mem (j₀.comp ((m1.trans m2).ground B)))))))))


variable (ts : Terms C₀ d T)
include ts

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Terms.by_mark (p : C₀ i x) (q : C₀ j y) :
    AheadOf C₀ i j ↔ mem y x ∨ (x = y ∧ mem i j) := by
  refine ⟨?_,fun h => ⟨_,_,p,q,h⟩⟩
  rintro ⟨a,b,r,t,u⟩
  obtain rfl := ts.valid.single ((ts.exactDom _).mpr ⟨_,p⟩) p r
  obtain rfl := ts.valid.single ((ts.exactDom _).mpr ⟨_,q⟩) q t
  exact u

theorem Terms.order : Ordered d (AheadOf C₀) := by
  refine ordered_finite s (aheadOf_low s ts.valid.low) ts.finite ?_ ?_ ?_
  · intro i n
    obtain ⟨x,p⟩ := (ts.exactDom _).mp n
    rw [ts.by_mark p p]
    exact fun h => h.elim (SetTree.irrefl _) (fun q => SetTree.irrefl _ q.2)
  · intro i j n m
    obtain ⟨x,p⟩ := (ts.exactDom _).mp n
    obtain ⟨y,q⟩ := (ts.exactDom _).mp m
    rw [ts.by_mark p q,ts.by_mark q p]
    rcases SetTree.Build.compare _ _ (member_ord ts.ord (ts.valid.small n p))
      (member_ord ts.ord (ts.valid.small m q)) with h|rfl|h
    · exact .inr (.inr (.inl h))
    · rcases SetTree.Build.compare _ _ (ts.columns _ n) (ts.columns _ m) with h|h|h
      · exact .inl (.inr ⟨rfl,h⟩)
      · exact .inr (.inl h)
      exact .inr (.inr (.inr ⟨rfl,h⟩))
    exact .inl (.inl h)
  intro i j k n m l
  obtain ⟨x,p⟩ := (ts.exactDom _).mp n
  obtain ⟨y,q⟩ := (ts.exactDom _).mp m
  obtain ⟨z,r⟩ := (ts.exactDom _).mp l
  rw [ts.by_mark p q,ts.by_mark q r,ts.by_mark p r]
  rintro (u|⟨rfl,u⟩) (v|⟨rfl,v⟩)
  · exact .inl ((member_ord ts.ord (ts.valid.small n p)).1 _ u _ v)
  · exact .inl u
  · exact .inl v
  exact .inr ⟨rfl,(ts.columns _ l).1 _ v _ u⟩

#print axioms Terms.order

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
