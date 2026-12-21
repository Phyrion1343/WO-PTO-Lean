import OneYTruth.WeakTR.PortPullFrame

/-! The two presentations calculate identical payment cones and warm columns. -/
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

variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Columns D d f l₀ d' f' l₁)
include src raw col

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.kinds (p : D i v) : Kind l₀ i k ↔ Kind l₁ v k := by
  refine ⟨fun h => ?_,col.kind p⟩
  obtain ⟨_,_,r⟩ := raw.mark (col.ends p).2
  obtain rfl := h.unique src.data.single (col.kind p ⟨_,r⟩)
  exact ⟨_,r⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.ordinary (p : D i v) : Ordinary l₀ i ↔ Ordinary l₁ v := by
  unfold Ordinary
  rw [col.kinds src raw p,col.kinds src raw p]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Columns.chip (p : D i v) : Chip l₀ i ↔ Chip l₁ v := by
  unfold Chip
  rw [col.kinds src raw p,col.kinds src raw p]

variable (low : WRel D) (inj : ∀ i j v, D i v → D j v → i = j)
include low inj

theorem Columns.trace (p : D i v) (q : D x y) :
    Trace (Link f c) i x ↔ Trace (Link f' c) v y := by
  constructor
  · intro l
    refine l.lift s (D:=D) (src.inside c) (col.ends p).1 (link_low s _ _) low
      (link_low s _ _) col.single p q ?_
    intro a b z m r _ _ h
    obtain ⟨_,t⟩ := col.all _ (src.inside _ _ _ m r)
    exact ⟨_,t,.edge ((col.links src raw h).mpr ⟨_,r,t⟩)⟩
  intro l
  let E := fun x y => D y x
  have ht : WRel E := fun x y => low y x
  have h : Single E := fun _ _ _ a b => inj _ _ _ a b
  refine l.lift s (D:=E) (raw.inside c) (col.ends p).2 (link_low s _ _) ht
    (link_low s _ _) h p q ?_
  intro a b z _ r _ _ m
  obtain ⟨_,r,t⟩ := (col.links src raw m).mp r
  exact ⟨_,t,.edge r⟩

theorem Columns.cone (p : D i v) (q : D x y) :
    Cone f l₀ c x i ↔ Cone f' l₁ c y v := by
  unfold Cone
  rw [col.ordinary src raw p,col.trace s src raw low inj p q]

theorem Columns.warm (p : D i v) (q : D x y) :
    Warm f l₀ c x i ↔ Warm f' l₁ c y v := by
  have h : i = x ↔ v = y :=
    ⟨fun e => col.single (e ▸ p) q,fun e => inj _ _ _ (e ▸ p) q⟩
  unfold Warm Interior
  rw [col.cone s src raw low inj p q,ne_eq,h,col.chip src raw p,
    col.trace s src raw low inj p q]

#print axioms Columns.warm

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
