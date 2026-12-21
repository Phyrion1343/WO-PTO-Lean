import OneYTruth.WeakTR.PortFocusScene

/-! Actual change of focus at R@1. The shortest bad copy list supplies the bad next state, not necessarily the original length. -/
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


variable (pr : Projection (SimplePlay J b) D scene g h top d p₀ f l₀ e p₁ f' l₁)
    (bk : Register.Ledger (SimplePlay J b) K scene a g k top h c)
    (frozen : Frozen (SimplePlay J b) J b scene top good lib)
    (playLow : WRel (SimplePlay J b))
include pr bk frozen playLow

theorem Projection.focus_charge (r : Rooted (lookup p₁) e)
    (inside : mem (Diagram e p₁ f' l₁) scene) (lab : Labelled (Diagram e p₁ f' l₁))
    (last₀ : D i v) (tip₀ : Bare e p₁ l₁ v)
    (pay : CanPay f' l₁ v (tag₁ A)) (target : Link f' (tag₁ A) v (zero A))
    (issue : Result p₁ f' l₁ v (zero A) (tag₁ A) t y)
    (bad : Bad (SimplePlay J b) y) :
    ∃ z w, Bad (SimplePlay J b) z ∧ mem z scene ∧ Labelled z ∧
      Project (SimplePlay J b) scene g h top z w ∧ LockedPlay J b (Diagram d p₀ f l₀) w := by
  have nz : v ≠ zero A := by
    intro x
    exact SetTree.irrefl _ (x ▸ (pr.raw.prior _ _ _ target).2)
  have ne : i ≠ zero A := fun h => nz ((pr.root last₀).mp h)
  obtain ⟨_,_,u,w⟩ := state_data frozen.closed inside
  have mk := scene_marked frozen inside lab
  have v₀ := tip₀.1.1
  have q := pr.bare s last₀ tip₀
  rcases focus_first s frozen playLow pr.raw r target issue bad u w with
    ⟨z,del,bad'⟩|⟨_,z,_,z',iss,fr,fr',_,ind⟩
  · obtain ⟨y,b,c,h⟩ := pr.delete s last₀ tip₀ del
    have m := del.in_scene s frozen.closed frozen.numbers pr.raw v₀ u w
    exact ⟨_,_,bad',m,del.labelled (Labelled.unpack.mp lab) v₀ pr.raw.tree.ord,h,
      RunMove.unpack.mpr ⟨c,pr.vis,.inr ⟨_,q,fun p => ne p.2,.inl (.inl b)⟩⟩⟩
  obtain ⟨_,_,lst,res,bad',_,_,next,_,_,small,ok⟩ := iss
  have a := res.in_scene s frozen.closed frozen.numbers pr.raw target u w
  have pos := Le.up (at_zero (member_ord lst.ord next.1)).symm lst.ord next.1
  have step : RunMove J (tag₂ A) b (Diagram e p₁ f' l₁) z :=
    RunMove.unpack.mpr ⟨fr,pr.raw,.inr ⟨_,tip₀,fun t => tag₁₂ A t.1.symm,
      .inl (.inr (.inl ⟨_,_,_,_,pay,target,fun t => tag₁₂ A t.1.symm,pos,lst,res⟩))⟩⟩
  obtain ⟨v',edge⟩ := r v v₀ nz
  have app := ind.appended pr.raw edge fr' fr (small.rooted s pr.raw v₀ r)
  obtain ⟨x,p,k⟩ := (pr.columns.links pr.vis pr.raw last₀).mp target
  obtain rfl := (pr.root k).mpr rfl
  have reset : ResetAt (tag₁ A) f l₀ i := .inr ⟨rfl,pr.columns.can pr.vis pr.raw last₀ pay,p⟩
  obtain ⟨_,t,m⟩ := pr.issue_step s bk last₀ tip₀ edge frozen.closed frozen.numbers app ok a fr
    mk.2.1 reset J b
  exact ⟨_,_,bad',a,step.labelled lab,t,m⟩

#print axioms Projection.focus_charge

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
