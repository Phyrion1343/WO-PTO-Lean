import OneYTruth.WeakTR.PortOverlapLow

/-! Whole-game simulation with an identical set of real actions and a certified replacement for each issue (§3.1). -/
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

def Pays (L J K : Class₂ A) (a b : Obj A) :=
  ∀ {w w' c j m v}, Word (zero A) c w → Word (zero A) c w' → Facing L w w' →
    Guards w' → Tender K a w' j m v → Guards w ∧ Tender J b w j m v

variable (pay : Pays L J K a b)
include pay

theorem Aligned.act (cmp : Aligned L d f f') (frm : Frame d p₀ f' l₀) (n : mem u d)
    (q : Act K o a p₀ f' l₀ u z) (r : Framed z) :
    ∃ y, Act J o b p₀ f l₀ u y ∧ AlignedState L y z := by
  obtain ⟨awake,_,_,_,_,i,h,l,c,p⟩ := q
  obtain ⟨_,j⟩ := (cmp.left.2 _ n).exists
  obtain ⟨_,w,w',v⟩ := cmp.pair j i
  obtain ⟨g,t⟩ := pay w w' v h c
  have m := Le.down (c.position w').2 w'.finish c.bound
  obtain ⟨_,step,k⟩ := cmp.install s frm n ⟨_,i,w'⟩ (.inl m) p r
  have aw : Awake o f u := by unfold Awake; rw [cmp.links]; exact awake
  exact ⟨_,⟨aw,_,_,_,_,j,g,cmp.may.mpr l,t,step⟩,k⟩

theorem Aligned.turn (cmp : Aligned L d f f') (frm : Frame d p₀ f' l₀)
    (q : Turn K o a d p₀ f' l₀ z) (r : Framed z) :
    ∃ y, Turn J o b d p₀ f l₀ y ∧ AlignedState L y z := by
  rcases q with t|⟨u,p,q,l|l⟩
  · obtain ⟨_,v,m⟩ := cmp.splitMove s frm t
    exact ⟨_,.inl v,m⟩
  · obtain ⟨_,v,m⟩ := cmp.bareMove s frm p.1.1 l r
    exact ⟨_,.inr ⟨_,p,q,.inl v⟩,m⟩
  obtain ⟨_,v,m⟩ := cmp.act s pay frm p.1.1 l r
  exact ⟨_,.inr ⟨_,p,q,.inr v⟩,m⟩

theorem AlignedState.play (cmp : AlignedState L y z) (q : RunMove K o a z z') :
    ∃ y', RunMove J o b y y' ∧ AlignedState L y' z' := by
  obtain ⟨_,_,_,_,_,rfl,rfl,h,g,c⟩ := cmp
  obtain ⟨r,_,u⟩ := RunMove.unpack.mp q
  obtain ⟨_,v,n⟩ := c.turn s pay g u r
  exact ⟨_,RunMove.unpack.mpr ⟨n.frames.1,h,v⟩,n⟩

theorem transfer_bad (l : WRel L) (off : OffReal L) (j : WRel J) (k : WRel K)
    (cmp : AlignedState L y z) (q : Bad (RunMove K o a) z) : Bad (RunMove J o b) y := by
  refine simulate s (J:=RunMove K o a) (K:=RunMove J o b) (L:=fun z y => AlignedState L y z)
    (RunMove.low s k _ _) (RunMove.low s j _ _) (overlap_wide s l off) ?_ cmp q
  intro z y c v
  obtain ⟨_,u,v'⟩ := Bad.move s v
  obtain ⟨_,p,r⟩ := c.play s pay u
  exact ⟨_,_,v',r,p⟩

#print axioms transfer_bad

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
