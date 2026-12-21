import OneYTruth.WeakTR.PortTreePath

/-! Strict decrease propagates along the path, including a possible mark reset. -/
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

def Depth (d p : Obj A) : ℕ → Obj A → Prop
  | 0, i => ∀ j, mem j d → ¬lookup p j i
  | n+1, i => ∀ j, mem j d → lookup p j i → Depth d p n j

variable {V₀ V₁ : Price A} {ht : ℕ} {M₀ M₁ M₂ : Obj A}

variable (src : Frame d p₀ f l₀) (mk₀ : MarkedBy d l₀ c)
    (tgt : Frame e p₁ f' l₁) (mk₁ : MarkedBy e l₁ c)
include src mk₀ tgt mk₁

variable (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
include rw₀

theorem Plan.down (pl : Plan c ht V₀ T) (bound : Depth d p₀ ht i)
    (n : mem i x) (tr : Trace (lookup p₀) x i)
    (p : V₀ d p₀ l₀ i y) (q : V₀ e p₁ l₁ i z) : mem z y := by
  induction ht using Nat.strong_induction_on generalizing V₀ T i y z with
  | h t ih =>
    have m := rw₀.cut
    obtain ⟨j,path,edge⟩ := src.tree.toRow.final_edge s tr m
      (fun e => SetTree.irrefl _ (e ▸ n))
    have nj := path.inside m src.tree.inside
    have l := along s src m path
    have lim := l.chain (rw₀.limit s) tgt.tree.ord
    have pos : 0 < t := by
      cases t with
      | zero => exact (bound j nj edge).elim
      | succ t => exact Nat.succ_pos _
    refine pl.parent_drop s src mk₀ tgt mk₁ pos nj lim edge ?_ ?_ p q
    · intro n' U a' _ prev v h b
      exact prev.early s src rw₀ mk₀ tgt mk₁ path edge h
    rintro n' U a' eq prev v nv l' z' y' r ⟨child,u⟩
    subst t
    have check (k : Le x v) : mem z' y' := by
      obtain ⟨a,_,_,_,_,_,_,mark,sm,ed,lab,img⟩ := rw₀.later s src n nv k child
      obtain rfl := only_child s src m path edge (.inr rfl) l a
      exact prev.copy_less s src mk₀ tgt mk₁ sm ed lab img mark r u
    rcases SetTree.Build.compare _ _ (member_ord tgt.tree.ord nv)
      (member_ord src.tree.ord m) with h|h|h
    · have old := (rw₀.prefix s src h).mpr child
      obtain rfl := only_child s src m path edge (.inl h) l' old
      exact ih n' (Nat.lt_succ_self _) prev (bound j nj edge) h path r u
    · exact check (.inr h.symm)
    exact check (.inl h)

#print axioms Plan.down

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
