import OneYTruth.WeakTR.PortMirrorFrame

/-! Internal real cones and hot membership are unchanged by binding the first external position to R. -/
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


variable {host : Obj A}
variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D t b host d p₀ f l₀ d' p₁ f' l₁)
include src raw col
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.may (r : D i v) (q : MayRead f' l₁ v j) : MayRead f l₀ i j := by
  rcases q with ⟨k,h⟩|⟨k,_,h,t⟩
  · exact .inl ⟨col.kind src.tables raw r k,col.size src.tables r h⟩
  exact .inr ⟨col.kind src.tables raw r k,_,col.size src.tables r h,t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.can (r : D i v) (q : CanPay f' l₁ v j) : CanPay f l₀ i j :=
  q.imp (col.may src raw r) fun t => ⟨col.kind src.tables raw r t.1,t.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.kinds (p : D i v) : Kind l₀ i k ↔ Kind l₁ v k := by
  refine ⟨fun h => ?_,col.kind src.tables raw p⟩
  obtain ⟨_,_,r⟩ := raw.mark (col.ends p).2
  obtain rfl := h.unique src.data.single (col.kind src.tables raw p ⟨_,r⟩)
  exact ⟨_,r⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.ordinary (p : D i v) : Ordinary l₀ i ↔ Ordinary l₁ v := by
  unfold Ordinary
  rw [col.kinds src raw p,col.kinds src raw p]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.chip (p : D i v) : Chip l₀ i ↔ Chip l₁ v := by
  unfold Chip
  rw [col.kinds src raw p,col.kinds src raw p]



theorem Mirrored.trace (p : D i v) (q : D x y) :
    Trace (Link f c) i x ↔ Trace (Link f' c) v y := by
  constructor
  · intro l
    refine l.lift s (D:=D) (src.inside c) (col.ends p).1 (link_low s _ _) col.low
      (link_low s _ _) col.single p q ?_
    intro a b z m r _ _ h
    obtain ⟨_,t⟩ := col.all _ (src.inside _ _ _ m r)
    exact ⟨_,t,.edge (col.send raw h r t)⟩
  exact col.chain s src.tables raw p q

theorem Mirrored.cone (p : D i v) (q : D x y) :
    Cone f l₀ c x i ↔ Cone f' l₁ c y v := by
  unfold Cone
  rw [col.ordinary src raw p,col.trace s src raw p q]

theorem Mirrored.warm (p : D i v) (q : D x y) :
    Warm f l₀ c x i ↔ Warm f' l₁ c y v := by
  have inj := fun i j v (a : D i v) (b : D j v) => col.inj src.tables a b
  have h : i = x ↔ v = y :=
    ⟨fun e => col.single (e ▸ p) q,fun e => inj _ _ _ (e ▸ p) q⟩
  unfold Warm Interior
  rw [col.cone s src raw p q,ne_eq,h,col.chip src raw p,
    col.trace s src raw p q]


#print axioms Mirrored.warm

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
