import OneYTruth.WeakTR.PortWeightSort

/-! The Hessenberg sum of the marked terms, computed in the fixed order of the column indices for equal marks. -/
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

def Sorted (C₀ : Class₂ A) (g i z : Obj A) :=
  ∃ j, lookup g j i ∧ C₀ j z

def NaturalSum (op C₀ : Class₂ A) (x : Obj A) :=
  ∃ d g t, (∀ i, mem i d ↔ ∃ j, C₀ i j) ∧ Positions d (AheadOf C₀) g t ∧
    Sum op (Sorted C₀ g) t x

theorem sorted_low (c : WRel C₀) (g₀ : Shown B Γ p) (i₀ : Shown B Γ q) (z₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Sorted C₀ (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s ((g₀.comp (m1.ground B)).entry h1 (i₀.comp (m1.ground B))))
      (c h1 (z₀.comp (m1.ground B)))))


variable (ts : Terms C₀ d T) (idx : Positions d (AheadOf C₀) g t)
include ts idx

theorem Terms.sorted_valid : Valid (Sorted C₀ g) t T := by
  refine ⟨sorted_low s ts.valid.low (.const _ g),?_,?_⟩
  · rintro _ _ _ _ ⟨j,r,u⟩ ⟨k,l,v⟩
    obtain rfl := idx.injective (ts.order s) r l
    exact ts.valid.single (idx.domain.domain r) u v
  rintro _ _ _ ⟨_,p,h⟩
  exact ts.valid.small (idx.domain.domain p) h

theorem Terms.count : mem t (omega A) :=
  finite_type s (ts.order s) idx ts.finite

omit idx in
theorem Terms.unsort (q : NaturalSum op C₀ x) :
    ∃ g t, Positions d (AheadOf C₀) g t ∧ Sum op (Sorted C₀ g) t x := by
  obtain ⟨u,g,t,p,r,h⟩ := q
  obtain rfl : u = d := SetTree.ext fun i => (p _).trans (ts.exactDom i).symm
  exact ⟨_,_,r,h⟩

omit idx in
theorem Terms.sum (bk : Bank op T (zero A) cap) : ∃ x, NaturalSum op C₀ x ∧ mem x cap := by
  obtain ⟨g,t,h⟩ := (ts.order s).positions s
  obtain ⟨x,y,z⟩ := total_sum s bk (ts.sorted_valid s h) (ts.count s h)
  exact ⟨_,⟨_,_,_,ts.exactDom,h,y⟩,z⟩

omit idx in
theorem Terms.small (bk : Bank op T (zero A) cap) (q : NaturalSum op C₀ x) :
    mem x cap := by
  obtain ⟨_,_,u,v⟩ := ts.unsort s q
  exact v.bound s (ts.count s u) bk (ts.sorted_valid s u)

#print axioms Terms.sum
#print axioms Terms.small

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
