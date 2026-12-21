import OneYTruth.WeakTR.PortTreeTail

/-! A strict decrease at the last active summand, allowing an empty replacement. -/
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

variable (bank₀ : Bank op T (zero A) cap) (p₀' : Valid R₀ d T)
    (p₁' : Valid R₁ e T) (nd : mem d (omega A)) (ne : mem e (omega A))
    (left₀ : Sum op R₀ d x) (right₀ : Sum op R₁ e y)
include bank₀ p₀' p₁' nd ne left₀ right₀

theorem replace_last (cut : mem i d) (lim : Le i e)
    (eq : ∀ k, mem k i → ∀ z, R₀ k z ↔ R₁ k z) (old : R₀ i j)
    (low : ∀ k, mem k e → Le i k → ∀ z, R₁ k z → mem z j) : mem y x := by
  obtain ⟨_,r,x₀⟩ := left₀
  obtain ⟨_,t,y₀⟩ := right₀
  have o := member_ord (omega_ord _) nd
  have o' := member_ord (omega_ord _) ne
  obtain ⟨a,l⟩ := r.at_cut s nd (.inl cut)
  obtain ⟨b,m⟩ := t.at_cut s ne lim
  have u := ((r.cut (.inl cut) o).change eq).agree s (below_finite lim ne)
    bank₀ (p₁'.cut lim o') (t.cut lim o') l m
  subst b
  obtain ⟨v,w,n⟩ := Register.next_index (below_finite lim ne)
  have le := later_le w o cut (member_ord (omega_ord _) n)
  obtain ⟨b,q,p⟩ := r.next _ _ cut n w _ l
  obtain ⟨_,h,k⟩ := p.resolve_left (fun z => z.1 _ old)
  obtain rfl := p₀'.single cut old h
  have bound := t.smaller s bank₀ p₁' ne lim m y₀ (p₀'.small cut old) k low
  exact (r.mono s bank₀ p₀' nd le q x₀).down
    (member_ord bank₀.cap (r.bound s nd bank₀ p₀' (.inr rfl) x₀)) bound

omit bank₀ p₀' p₁' nd ne left₀ right₀ in
theorem Sum.same (bank₀ : Bank op T (zero A) cap) (p₀' : Valid R₀ d T)
    (nd : mem d (omega A)) (left₀ : Sum op R₀ d x) (right₀ : Sum op R₁ d y)
    (eq : ∀ k, mem k d → ∀ z, R₀ k z ↔ R₁ k z) : x = y := by
  obtain ⟨_,r,k⟩ := right₀
  exact left₀.single s nd bank₀ p₀' ⟨_,r.change (fun _ m _ => (eq _ m _).symm),k⟩

omit bank₀ p₀' p₁' nd ne left₀ right₀ in
theorem Sum.empty (nd : mem d (omega A)) (left₀ : Sum op R₀ d x)
    (none : ∀ i, mem i d → ∀ j, ¬ R₀ i j) : x = zero A := by
  obtain ⟨_,r,l⟩ := left₀
  exact (r.constant s nd (at_zero (member_ord (omega_ord _) nd)).symm r.first l
    (fun _ m _ => none _ m)).symm

#print axioms replace_last

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
