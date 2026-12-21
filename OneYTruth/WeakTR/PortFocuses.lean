import OneYTruth.WeakTR.PortFocusTurn

/-! The two single-root reductions of §2.3 close the joint induction of §3.1. -/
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


theorem focus_reduction (low : WRel J) (b : Obj A) : Focuses J b := by
  intro x saves lab bad
  have test : WRel (SimplePlay J b) := RunMove.low s low (tag₂ A) b
  have play : WRel (LockedPlay J b) := RunMove.low s low (tag₁ A) b
  obtain ⟨scene,top,good,lib,m,fr⟩ := close s (K:=SimplePlay J b) (J:=J) b x test low
  obtain ⟨_,_,g,_,h,_,book⟩ := Register.ledger s (J:=SimplePlay J b) test scene fr.ord
  have frm : Framed x := by
    obtain ⟨_,_,_,_,_,rfl,f,_⟩ := saves
    exact Framed.unpack.mpr f
  refine history_simulation s (P₀:=Focused) (g:=g) (h:=h) test play
    (fun a => focused_def s a) fr m lab frm saves.focused ?_ bad
  rintro x y l a ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,pr⟩ pure z iz bz step
  obtain ⟨_,_,b,m,l,k,u⟩ := pr.focus_turn s book fr l a low
    (Focused.unpack.mp pure) iz bz step
  exact ⟨_,_,b,m,l,k,pure.step s u,u⟩

theorem archive_correct (bk : Directory s a J) (ba : mem b a)
    (closed : Frozen (LockedPlay J b) J b scene top good lib)
    (tab : Archive b good lib t) (n : WordAt b d r e) :
    ∀ out, Candidate b good lib r e out → Endorsed J d (installed t out) := by
  exact joint s bk ba closed tab (focus_reduction s (bk.wide s) _)
    (fun _ _ _ size _ h v z => formal_reduction s bk ba size h v z) n

#print axioms formal_reduction
#print axioms focus_reduction
#print axioms archive_correct

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
