import OneYTruth.WeakTR.PortTreeTotal

/-! Unicity and bounds for every partial sum, including nonstandard finite lengths. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Jump.congr (p : Jump op R₀ i a b) (same : ∀ j, R₀ i j ↔ R₁ k j) :
    Jump op R₁ k a b := by
  rcases p with ⟨h,rfl⟩|⟨j,r,t⟩
  · exact .inl ⟨fun j q => h _ ((same j).mpr q),rfl⟩
  exact .inr ⟨j,(same j).mp r,t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Tally.change (p : Tally op R₀ d f)
    (same : ∀ i, mem i d → ∀ j, R₀ i j ↔ R₁ i j) : Tally op R₁ d f := by
  refine ⟨p.first,p.unique,?_⟩
  intro i v m n l a r
  obtain ⟨b,t,k⟩ := p.next i v m n l _ r
  exact ⟨_,t,k.congr (same _ m)⟩

variable (size₀ : mem d (omega A)) (q₀ : Tally op R₀ d f)
include size₀ q₀

theorem Tally.at_cut (h : Le i d) : ∃ v, lookup f i v := by
  have o := member_ord (omega_ord A) size₀
  refine across s (S:=fun i => ∃ v, lookup f i v) ?_ (below_finite h size₀)
    ⟨_,q₀.first⟩ ?_
  · intro X Γ i a
    refine exObj s ?_
    intro Y Δ π m y b
    exact Defined.arithmetic s ((Expr.const _ f).entry (a.comp (m.ground B)) b)
  rintro x t m n l ⟨_,k⟩
  obtain ⟨_,y,_⟩ := q₀.next _ _ (h.down o m) n l _ k
  exact ⟨_,y⟩

omit size₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Tally.steps (p : Register.Later i v) (n : mem v (omega A))
    (m : mem i d) (x₀ : lookup f i x) (y₀ : lookup f v y) : Jump op R₀ i x y := by
  obtain ⟨_,t,k⟩ := q₀.next _ _ m n p _ x₀
  rwa [q₀.unique y₀ t]

variable (bank₀ : Bank op T (zero A) cap) (valid : Valid R₀ d T)
include bank₀ valid

theorem Tally.agree (p : Tally op R₀ d g) (v : lookup f d x) (w : lookup g d y) :
    x = y := by
  let P i := ∃ z, lookup f i z ∧ lookup g i z
  have low : Wide P := by
    intro X Γ i i₀
    exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (Defined.arithmetic s ((Expr.const _ f).entry (i₀.comp (m1.ground B)) h1))
      (Defined.arithmetic s ((Expr.const _ g).entry (i₀.comp (m1.ground B)) h1))))
  have h : P d := by
    refine across s (S:=P) low size₀ ⟨_,q₀.first,p.first⟩ ?_
    rintro i j n m l ⟨_,a,b⟩
    obtain ⟨_,x,r⟩ := q₀.next _ _ n m l _ a
    obtain ⟨_,y,t⟩ := p.next _ _ n m l _ b
    obtain rfl := r.single bank₀ valid t n
    exact ⟨_,x,y⟩
  obtain ⟨_,a,b⟩ := h
  exact (q₀.unique v a).trans (p.unique b w)

omit q₀ in
theorem Sum.single (r : Sum op R₀ d x) (t : Sum op R₀ d y) : x = y := by
  obtain ⟨_,p,a⟩ := r
  obtain ⟨_,q,b⟩ := t
  exact p.agree s size₀ bank₀ valid q a b

omit q₀ in
theorem Sum.bound (r : Sum op R₀ d x) : mem x cap := by
  obtain ⟨_,p,n⟩ := total_sum s bank₀ valid size₀
  exact r.single s size₀ bank₀ valid p ▸ n

theorem Tally.bound (h : Le i d) (v : lookup f i x) : mem x cap := by
  have o := member_ord (omega_ord A) size₀
  exact Sum.bound s (below_finite h size₀) bank₀ (valid.cut h o) ⟨_,q₀.cut h o,v⟩

#print axioms Tally.bound

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
