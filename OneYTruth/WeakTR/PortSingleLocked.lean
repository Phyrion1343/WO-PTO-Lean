import OneYTruth.WeakTR.PortSingleHeat

/-! Every locked step preserves a unique possible direct root. -/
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

variable (pure : OneRoot f) (frm : Frame d p₀ f l₀)
include pure frm

theorem Divide.one (lock : x = zero A → a = zero A)
    (q : Divide d p₀ f l₀ x m a z) : Focused z := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,k,_,p,_⟩ := q
  have r₀ := (packed_iff s).mp k
  apply Focused.unpack.mpr
  intro v z t ne
  obtain ⟨_,b,i,_,g,l,c⟩ := (Exact.get p).mp t
  obtain ⟨n,r,q⟩ := r₀.coordinates g
  have h : i ≠ zero A := by
    rintro rfl
    have y : b = zero A := q.elim id fun p => by
      have eq := lock (p.resolve_left (SetTree.zero _ _))
      exact (show Le b (zero A) from eq ▸ n).resolve_left (SetTree.zero _ _)
    subst b
    exact ne (r₀.pos.domain.single g (r₀.initial s r))
  obtain ⟨_,_,u⟩ := frm.words.2 _ _ l
  refine (pure _ _ l h).transport u ?_ c
  intro a b y m
  exact r₀.full n (r₀.ord.1 _ r _ (frm.prior _ _ _
    ⟨_,l,_,_,m,(u.limits m).2.1,.inr rfl⟩).2)

theorem BareMove.one (r : BareMove (tag₁ A) d p₀ f l₀ u z) : Focused z := by
  rcases r with ⟨_,_,_,rfl,_,p,_⟩|⟨_,_,_,_,_,l,lock,_,_,v⟩|⟨_,_,h⟩|⟨_,_,_,_,_,_,rfl,_,p,_⟩
  · exact Focused.unpack.mpr fun _ _ m => pure _ _ (p.get.mp m).2
  · obtain ⟨_,_,_,_,_,cuts,m,_,_,_,rfl,_,b,_⟩ := v
    have a := (packed_iff s).mp m
    apply Focused.unpack.mpr
    intro i z t ne
    obtain ⟨_,_,_,g,y⟩ := (Exact.get b).mp t
    obtain ⟨n,k,_⟩ := a.coordinates g
    exact Column.one s pure frm a (frm.input l cuts) n k g ne (fun h => lock ⟨rfl,h⟩) y
  · obtain ⟨fire,_,_,_,_,_,_,_,_,_,rfl,m,_,b,_⟩ := h
    have a := (packed_iff s).mp m
    apply Focused.unpack.mpr
    intro i z t ne
    obtain ⟨_,_,_,g,y⟩ := (Exact.get b).mp t
    obtain ⟨n,k,_⟩ := a.coordinates g
    exact HotColumn.one s pure frm fire a n k g ne y
  exact Focused.unpack.mpr fun _ _ m => pure _ _ (p.get.mp m).2

omit pure frm in
theorem Focused.step (a : Focused x) (b : LockedPlay J r x y) : Focused y := by
  obtain ⟨_,_,_,_,rfl,h⟩ := a
  obtain ⟨_,frm,v⟩ := RunMove.unpack.mp b
  rcases v with ⟨_,_,_,l,k⟩|⟨_,_,_,k|k⟩
  · exact k.one s h frm (fun t => l ⟨rfl,t⟩)
  · exact k.one s h frm
  exact k.one s h frm (tag₀₁ A).symm

#print axioms Focused.step

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
