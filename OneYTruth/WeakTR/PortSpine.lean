import OneYTruth.WeakTR.PortStandalone

/-! The visible columns form a parent-preserving increasing subsequence of the physical preorder. -/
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


structure Spine (D : Class₂ A) (d p e q : Obj A) : Prop where
  low : WRel D
  single : Single D
  ends : ∀ {i v}, D i v → mem i d ∧ mem v e
  all : ∀ i, mem i d → ∃ v, D i v
  lt : ∀ {i j v w}, D i v → D j w → (mem i j ↔ mem v w)
  parent : ∀ {i v w}, D i v → (lookup q v w ↔ ∃ j, lookup p i j ∧ D j w)

namespace Spine
variable (sp : Spine D d p₀ e p₁)
include sp

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem inj (o : IsOrd d) (a : D i v) (b : D j v) : i = j := by
  rcases SetTree.Build.compare _ _ (member_ord o (sp.ends a).1) (member_ord o (sp.ends b).1)
    with h|h|h
  · exact (SetTree.irrefl _ ((sp.lt a b).mp h)).elim
  · exact h
  exact (SetTree.irrefl _ ((sp.lt b a).mp h)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem le (a : D i v) (b : D j w) (l : Le i j) : Le v w :=
  l.elim (fun t => .inl ((sp.lt a b).mp t)) (fun t => .inr (sp.single (t ▸ a) b))

variable (vis : Preorder (lookup p₀) d) (raw : Preorder (lookup p₁) e)
include vis raw

theorem up (a : D i v) (b : D j w) (l : Trace (lookup p₀) i j) :
    Trace (lookup p₁) v w := by
  refine l.lift s (D:=D) vis.inside (sp.ends a).1 vis.low sp.low raw.low sp.single a b ?_
  intro x y z m t _ _ h
  obtain ⟨r,u⟩ := sp.all y (vis.inside _ _ m t)
  exact ⟨_,u,.edge ((sp.parent h).mpr ⟨_,t,u⟩)⟩

theorem down (a : D i v) (b : D j w) (l : Trace (lookup p₁) v w) :
    Trace (lookup p₀) i j := by
  let E := fun x y => D y x
  have k : WRel E := fun x y => sp.low y x
  have h : Single E := fun _ _ _ t r => sp.inj vis.ord t r
  refine l.lift s (D:=E) raw.inside (sp.ends a).2 raw.low k vis.low h a b ?_
  intro x y z _ t _ _ r
  obtain ⟨_,u,p⟩ := (sp.parent r).mp t
  exact ⟨_,p,.edge u⟩

theorem ancestor (a : D i v) (l : Trace (lookup p₁) v w) :
    ∃ j, D j w ∧ Trace (lookup p₀) i j := by
  let Q y := ∃ j, D j y ∧ Trace (lookup p₀) i j
  have low : Wide Q := by
    intro X Γ z h
    refine exObj s ?_
    intro Y Δ π t j k
    exact (sp.low k (h.comp (t.ground B))).and (trace_low s vis.low (.const _ i) k)
  refine l.induct s (S:=Q) raw.inside (sp.ends a).2 low ⟨_,a,.refl _ _⟩ ?_
  rintro x y _ t ⟨_,h,k⟩
  obtain ⟨_,u,p⟩ := (sp.parent h).mp t
  exact ⟨_,p,k.trans (.edge u)⟩
end Spine

#print axioms Spine.ancestor
#print axioms Spine.up
#print axioms Spine.down

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
