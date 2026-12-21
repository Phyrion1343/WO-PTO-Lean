import OneYTruth.WeakTR.PortTreeUntouched

/-! The last affected child and the undisturbed prefix at each ancestor. -/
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

variable (src : Frame d p₀ f l₀)
include src

omit [Nonempty R] in
theorem along (m : mem x d) (t : Trace (lookup p₀) x j) : Le j x :=
  t.le s src.tree.inside m (member_ord src.tree.ord m) (fun _ _ n p => src.tree.back n p)

theorem only_child (m : mem x d) (t : Trace (lookup p₀) x j)
    (edge : lookup p₀ j i) (h : Le v x) (l : Le j v) (p : lookup p₀ v i) : j = v := by
  rcases l with l|l
  · obtain ⟨_,u,b⟩ := src.tree.over s m t h l
    obtain rfl := src.tree.single p u
    have nj := t.inside m src.tree.inside
    have ni := src.tree.inside _ _ nj edge
    exact (opposite (member_ord src.tree.ord ni) b (src.tree.back nj edge)).elim
  exact l

theorem earlier_clear (m : mem x d) (t : Trace (lookup p₀) x j)
    (edge : lookup p₀ j i) (h : mem v j) (p : lookup p₀ v i) :
    ¬Trace (lookup p₀) x v := by
  intro r
  have e := only_child s src m r p (along s src m t) (.inl h) edge
  exact SetTree.irrefl _ (e ▸ h)

variable (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
include rw₀

variable {V₀ V₁ : Price A} {ht : ℕ} {M₀ M₁ M₂ : Obj A}

variable (mk₀ : MarkedBy d l₀ c) (tgt : Frame e p₁ f' l₁) (mk₁ : MarkedBy e l₁ c)
include mk₀ tgt mk₁

theorem Plan.early (pl : Plan c ht V₀ T) (t : Trace (lookup p₀) x j)
    (edge : lookup p₀ j i) (h : mem v j) :
    Child V₀ d p₀ l₀ i v z ↔ Child V₀ e p₁ l₁ i v z := by
  have l := (along s src rw₀.cut t).down (member_ord src.tree.ord rw₀.cut) h
  by_cases p : lookup p₀ v i
  · exact pl.unchanged s src mk₀ tgt mk₁ rw₀ l (earlier_clear s src rw₀.cut t edge h p)
  exact iff_of_false (fun u => p u.1) (fun u => p ((rw₀.prefix s src l).mpr u.1))

#print axioms Plan.early

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
