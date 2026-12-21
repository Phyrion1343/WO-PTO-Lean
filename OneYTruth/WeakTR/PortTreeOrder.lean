import OneYTruth.WeakTR.PortTreeCongr

/-! An unchanged list of children leaves only the mark to compare. -/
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

variable {V₀ V₁ : Price A} {ht : ℕ} {M₀ M₁ M₂ : Obj A}

variable (src : Frame d p₀ f l₀) (mk₀ : MarkedBy d l₀ c)
    (tgt : Frame e p₁ f' l₁) (mk₁ : MarkedBy e l₁ c)
include src mk₀ tgt mk₁

theorem Plan.equal (pl : Plan c ht V₀ T)
    (corr : Correspond D d p₀ i e p₁ v)
    (ch : ∀ {n : ℕ} {U : Price A} {k}, ht = n+1 → Plan c n U k →
      ∀ {j w x y}, D j w → lookup p₀ j i → U d p₀ l₀ j x → U e p₁ l₁ w y → x = y)
    (lab : ∀ {m n}, MarkAt l₀ i m → MarkAt l₁ v n → m = n)
    (u : V₀ d p₀ l₀ i x) (t : V₀ e p₁ l₁ v y) : x = y := by
  cases pl with
  | leaf => exact lab u t
  | rise prev bank scale =>
    obtain ⟨_,_,a,b,k⟩ := u
    obtain ⟨_,_,a',b',k'⟩ := t
    obtain rfl := prev.same_sum s src mk₀ tgt mk₁ bank corr (ch rfl prev) a a'
    obtain rfl := lab b b'
    exact scale.single _ _ _ _ k k'

theorem Plan.cheaper (pl : Plan c ht V₀ T)
    (corr : Correspond D d p₀ i e p₁ v)
    (ch : ∀ {n : ℕ} {U : Price A} {k}, ht = n+1 → Plan c n U k →
      ∀ {j w x y}, D j w → lookup p₀ j i → U d p₀ l₀ j x → U e p₁ l₁ w y → x = y)
    (lab : ∀ {m n}, MarkAt l₀ i m → MarkAt l₁ v n → mem n m)
    (u : V₀ d p₀ l₀ i x) (t : V₀ e p₁ l₁ v y) : mem y x := by
  cases pl with
  | leaf => exact lab u t
  | rise prev bank scale =>
    obtain ⟨_,_,a,b,k⟩ := u
    obtain ⟨_,_,a',b',k'⟩ := t
    obtain rfl := prev.same_sum s src mk₀ tgt mk₁ bank corr (ch rfl prev) a a'
    exact (scale.less _ _ _ _ _ _ k' k).mpr (.inr ⟨rfl,lab b b'⟩)

theorem Plan.parent_drop (pl : Plan c ht V₀ T) (pos : 0 < ht)
    (cut : mem j d) (lim : Le j e) (old : lookup p₀ j i)
    (early : ∀ {n : ℕ} {U : Price A} {k}, ht = n+1 → Plan c n U k →
      ∀ v, mem v j → ∀ z, Child U d p₀ l₀ i v z ↔ Child U e p₁ l₁ i v z)
    (tail : ∀ {n : ℕ} {U : Price A} {k}, ht = n+1 → Plan c n U k →
      ∀ v, mem v e → Le j v → ∀ z w, U d p₀ l₀ j w → Child U e p₁ l₁ i v z → mem z w)
    (u : V₀ d p₀ l₀ i x) (t : V₀ e p₁ l₁ i y) : mem y x := by
  cases pl with
  | leaf => exact False.elim (Nat.lt_irrefl _ pos)
  | rise prev bank scale =>
    obtain ⟨_,_,a,_,k⟩ := u
    obtain ⟨_,_,a',_,k'⟩ := t
    obtain ⟨w,h⟩ := prev.price s src mk₀ cut
    refine (scale.less _ _ _ _ _ _ k' k).mpr (.inl ?_)
    exact replace_last s bank (prev.children s src mk₀ i) (prev.children s tgt mk₁ i)
      src.size tgt.size a a' cut lim (early rfl prev) ⟨old,h⟩
      (fun v m l z => tail rfl prev v m l z w h)

#print axioms Plan.parent_drop

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
