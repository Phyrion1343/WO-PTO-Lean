import OneYTruth.WeakTR.PortSumStep

/-! A bad play in a disjoint sum implies a bad play in a summand. The path in the summand is an internal real. -/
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


variable {o : Obj A}

theorem SumOf.bad_right (k : WRel J) (free₀ : o ≠ tag₁ A) (m : SumOf x y z)
    (good₀ : ¬ Bad (RunMove J o a) x) (h : Bad (RunMove J o a) z) :
    Bad (RunMove J o a) y := by
  obtain ⟨scene,nums,cl⟩ := SetTree.closed (omega A)
  have l : WRel (RunMove J o a) := RunMove.low s k o a
  refine simulate s (J:=RunMove J o a) (K:=RunMove J o a) (L:=fun z y => SumOf x y z)
    l l (fun a b => sum_low s x b a) ?_ m h
  intro v w r b
  have orig := r
  obtain ⟨_,_,_,_,d,_,_,_,_,_,_,_,_,rfl,rfl,rfl,left,src,raw,lim,t,sep⟩ := r
  rcases at_zero src.tree.ord with e|n
  · subst d
    rw [orig.nil_right] at b
    exact (good₀ b).elim
  obtain ⟨_,q,r'⟩ := Bad.move s b
  obtain ⟨_,v,w⟩ := sep.step s src raw left lim t free₀ cl nums n q
  exact ⟨_,_,r',w,v⟩

theorem SumOf.stops (k : WRel J) (free₀ : o ≠ tag₁ A) (m : SumOf x y z)
    (l : ¬ Bad (RunMove J o a) x) (r : ¬ Bad (RunMove J o a) y) :
    ¬ Bad (RunMove J o a) z :=
  fun h => r (m.bad_right s k free₀ l h)

#print axioms SumOf.stops

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
