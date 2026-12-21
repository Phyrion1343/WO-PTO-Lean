import OneYTruth.WeakTR.PortFocuses

/-! The locked word in the physical diagram survives every move of the locked game. -/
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


def Retains (w x : Obj A) :=
  ∃ d p f l, x = Diagram d p f l ∧ lookup f (zero A) w

theorem retain_word (frm : Frame d p₀ f l₀) (look : lookup f (zero A) w)
    (lock : Locked b w) (step : Turn J (tag₁ A) a d p₀ f l₀ z) : Retains w z := by
  rcases step with ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,k,_,p,_⟩|⟨u,tip,nonroot,next⟩
  · have g := (packed_iff s).mp k
    obtain ⟨_,l,_,m⟩ := p.change s frm g (g.original s (frm.full.domain look)) look lock.1
    obtain rfl := moved_unique m (empty_mapping frm.prior look lock.1)
    exact ⟨_,_,_,_,rfl,l⟩
  have lt : mem (zero A) u := (at_zero (member_ord frm.tree.ord tip.1.1)).resolve_left
    (fun q => nonroot ⟨rfl,q.symm⟩)
  rcases next with (⟨_,_,_,rfl,_,p,_⟩|⟨_,_,_,_,_,_,_,_,_,v⟩|⟨_,_,h⟩|⟨_,_,_,_,_,_,rfl,_,p,_⟩)|act
  · exact ⟨_,_,_,_,rfl,p.get.mpr ⟨lt,look⟩⟩
  · obtain ⟨_,_,_,_,_,_,k,_,_,_,rfl,ed,wd,lab⟩ := v
    exact ⟨_,_,_,_,rfl,(preserved s ((packed_iff s).mp k) frm.tree tip.1.1 ed wd lab).word lt |>.mpr look⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,k,ed,wd,lab⟩ := h
    exact ⟨_,_,_,_,rfl,(hot_preserved s ((packed_iff s).mp k) frm.tree tip.1.1 ed wd lab).word lt |>.mpr look⟩
  · exact ⟨_,_,_,_,rfl,p.get.mpr ⟨lt,look⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k,_,rfl,ed,lab,wd⟩ := act
  exact ⟨_,_,_,_,rfl,(graft_preserved s (scale_iff.mp k) ed lab wd).word lt |>.mpr look⟩

theorem Saves.step (q : Saves b x) (step : LockedPlay J a x y) : Saves b y := by
  have focus := q.focused.step s step
  obtain ⟨_,_,_,_,w,rfl,frm,l,lock,_⟩ := q
  obtain ⟨h,_,t⟩ := RunMove.unpack.mp step
  obtain ⟨d,p,f,l,rfl,word⟩ := retain_word s frm l lock t
  have r := Framed.unpack.mp h
  have pr := initial_projection s (J:=J) (scene:=a) (g:=a) (h:=a) (a:=a) r
  have pure := Focused.unpack.mp focus
  refine ⟨_,_,_,_,_,rfl,r,word,lock,?_,?_⟩
  · intro i m u
    by_contra n
    obtain ⟨_,k⟩ := pr.rooted s pure i m n
    exact u _ k
  intro i m ne
  obtain ⟨_,k⟩ := r.word m
  obtain ⟨_,t⟩ := pure _ _ k ne
  exact ⟨_,_,k,t⟩

#print axioms Saves.step

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
