import OneYTruth.WeakTR.PortRootScene

/-! Projection to the locked game. Only a split at zero and a payment at R@1 require another choice of continuation. -/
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
    (book : Register.Ledger (SimplePlay J b) K scene a g k top h c)
    (fr : Frozen (SimplePlay J b) J b scene top good lib)
    (inside : mem (Diagram e p₁ f' l₁) scene) (lab : Labelled (Diagram e p₁ f' l₁))
include pr book fr inside lab

theorem Projection.focus_divide (low : WRel J) (tgt : Framed y)
    (iy : mem y scene) (ly : Labelled y)
    (q : Divide e p₁ f' l₁ x m n₀ y) (bad : Bad (SimplePlay J b) y) :
    ∃ z w, Bad (SimplePlay J b) z ∧ mem z scene ∧ Labelled z ∧
      Project (SimplePlay J b) scene g h top z w ∧ LockedPlay J b (Diagram d p₀ f l₀) w := by
  by_cases t : x = zero A
  · subst x
    obtain ⟨_,r,l⟩ := choose_root s low pr.raw q bad
    have m := r.single_scene s fr.closed fr.numbers pr.raw inside
    have n := r.labelled pr.raw (Labelled.unpack.mp lab)
    obtain ⟨_,_,_,_,eq,f,_⟩ := r.sound s pr.raw (scene_marked fr inside lab)
    obtain ⟨_,k,p⟩ := pr.split_step s book fr (tag₁₂ A).symm inside lab
      ⟨_,_,_,_,eq,f⟩ m n r (o':=tag₁ A) (fun _ => rfl)
    exact ⟨_,_,l,m,n,k,p⟩
  obtain ⟨_,k,p⟩ := pr.split_step s book fr (tag₁₂ A).symm inside lab tgt iy ly q
    (o':=tag₁ A) (fun a => (t a.2).elim)
  exact ⟨_,_,bad,iy,ly,k,p⟩

theorem Projection.focus_turn (low : WRel J) (pure : OneRoot f)
    (iy : mem y scene) (bad : Bad (SimplePlay J b) y)
    (step : SimplePlay J b (Diagram e p₁ f' l₁) y) :
    ∃ z w, Bad (SimplePlay J b) z ∧ mem z scene ∧ Labelled z ∧
      Project (SimplePlay J b) scene g h top z w ∧ LockedPlay J b (Diagram d p₀ f l₀) w := by
  have ly := RunMove.labelled lab step
  obtain ⟨tgt,_,turn⟩ := RunMove.unpack.mp step
  rcases turn with ⟨_,_,_,_,q⟩|⟨v,tip,_,q⟩
  · exact pr.focus_divide s book fr inside lab low tgt iy ly q bad
  rcases pr.cover _ tip.1.1 with ⟨i,p⟩|⟨_,p⟩
  · have ne := SimplePlay.nonroot pr.raw tip.1.1 q bad
    have aux : (BareMove (tag₁ A) e p₁ f' l₁ v y ∨ Act J (tag₁ A) b p₁ f' l₁ v y) →
        ∃ z w, Bad (SimplePlay J b) z ∧ mem z scene ∧ Labelled z ∧
      Project (SimplePlay J b) scene g h top z w ∧ LockedPlay J b (Diagram d p₀ f l₀) w := by
      intro r
      obtain ⟨_,k,t⟩ := pr.visible_turn s fr.closed fr.numbers p tip (fun l => ne l.2) r tgt
      exact ⟨_,_,bad,iy,ly,k,t⟩
    rcases q with (z|⟨x,j,t,n,pay,l,_,a,h,r⟩|z|⟨z,_⟩)|⟨a,r⟩
    · exact aux (.inl (.inl z))
    · by_cases eq : x = zero A ∧ j = tag₁ A
      · obtain ⟨rfl,rfl⟩ := eq
        exact pr.focus_charge s book fr (RunMove.low s low (tag₂ A) b)
          (pr.rooted s pure) inside lab p tip pay l r bad
      exact aux (.inl (.inr (.inl ⟨_,_,_,_,pay,l,fun q => eq q.2,a,h,r⟩)))
    · exact aux (.inl (.inr (.inr (.inl z))))
    · obtain ⟨_,l⟩ := pr.paying pure p ne
      exact ((z.resolve_right (fun m => tag₁₂ A m.1.symm)).2 _ _ l).elim
    exact aux (.inr ⟨.inr (a.resolve_left (tag₀₂ A).symm),r⟩)
  obtain ⟨_,t,r⟩ := pr.turn_step s book fr (tag₁₂ A).symm inside lab tgt iy ly tip q p (tag₁ A)
  exact ⟨_,_,bad,iy,ly,t,r⟩

#print axioms Projection.focus_turn

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
