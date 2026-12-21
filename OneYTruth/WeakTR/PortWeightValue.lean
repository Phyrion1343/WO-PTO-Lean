import OneYTruth.WeakTR.PortWeightDrop

/-! The extra 1 in (8) is added after the terms, including any other zero exponents. -/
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

def Weight (op C₀ : Class₂ A) (w : Obj A) :=
  ∃ x, NaturalSum op C₀ x ∧ Register.Later x w ∧ IsOrd w

variable (ts : Terms C₀ d T) (bk : Bank op T (zero A) cap) (pos : mem (zero A) T)
include ts bk pos

theorem Terms.weight : ∃ w, Weight op C₀ w := by
  obtain ⟨x,h,n⟩ := ts.sum s bk
  obtain ⟨y,_,step⟩ := bk.inside _ pos _ n
  have u := (bk.rule _ pos _ _).mp step
  exact ⟨_,x,h,u.unit (member_ord bk.cap n),u.1⟩

theorem Terms.limits (q : Weight op C₀ w) : mem (zero A) w ∧ mem w cap := by
  obtain ⟨x,h,l,o⟩ := q
  have n := ts.small s bk h
  obtain ⟨y,m,step⟩ := bk.inside _ pos _ n
  have u := (bk.rule _ pos _ _).mp step
  have eq := later_same l (u.unit (member_ord bk.cap n)) o u.1
  exact ⟨Le.up (at_zero (member_ord bk.cap n)).symm o l.1,eq.symm ▸ m⟩

omit pos in
theorem Pairs.equal_weight (us : Terms C₁ e T) (pr : Pairs D C₀ C₁ d e)
    (left : ∀ i, mem i d → ∃ j, D i j) (right : ∀ j, mem j e → ∃ i, D i j)
    (p : Weight op C₀ v) (q : Weight op C₁ w) : v = w := by
  obtain ⟨_,a,l,o⟩ := p
  obtain ⟨_,b,r,u⟩ := q
  obtain rfl := pr.same s ts us bk left right a b
  exact later_same l r o u

omit pos in
theorem Terms.unique_weight (p : Weight op C₀ v) (q : Weight op C₀ w) : v = w := by
  have pr : Pairs (fun i j => mem i d ∧ i = j) C₀ C₀ d d := by
    refine ⟨fun i j => Defined.arithmetic s ((i.mem (.const _ d)).and (i.eq j)),?_,?_,?_⟩
    · rintro i j ⟨m,rfl⟩
      exact ⟨m,m⟩
    · rintro i j u v ⟨_,rfl⟩ ⟨_,rfl⟩
      rfl
    rintro i j k ⟨_,rfl⟩
    rfl
  exact pr.equal_weight s ts bk ts (fun _ m => ⟨_,m,rfl⟩) (fun _ m => ⟨_,m,rfl⟩) p q

omit pos in
theorem Pairs.drop_weight (us : Terms C₁ e T) (pr : Pairs D C₀ C₁ d e)
    (charge : C₀ i j)
    (left : ∀ k, mem k d → k ≠ i → ∃ v, D k v)
    (right : ∀ v z, C₁ v z → ¬mem z j → ∃ k, D k v ∧ mem k i)
    (p : Weight op C₀ v) (q : Weight op C₁ w) : mem w v := by
  obtain ⟨_,a,l,o⟩ := p
  obtain ⟨_,b,r,u⟩ := q
  have h := pr.drop s ts us bk charge left right a b
  exact (Prices.later_le r (member_ord o l.1) h u).up o l.1

#print axioms Terms.limits
#print axioms Pairs.drop_weight

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
