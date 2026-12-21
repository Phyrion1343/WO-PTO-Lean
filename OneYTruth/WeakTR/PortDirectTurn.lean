import OneYTruth.WeakTR.PortDetachedStep

/-! Project one bad continuation of the formal-root test to the simple game. -/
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
variable (bk : Directory s a J) (ba : mem b a) (width₀ : WordAt b d r b)
    (seal₀ : Sealed t d r b w) (length₀ : Word (zero A) b w)
    (ih : Accepted (Endorsed J) t d r b)
include bk ba width₀ seal₀ length₀ ih
variable (pr : Projection (Test J d) D scene g h top d' p₀ f l₀ e p₁ f' l₁)
    (book : Register.Ledger (Test J d) K scene base g k top h c)
    (fr : Frozen (Test J d) (prior J d) d scene top good lib)
    (cm : CommonRoot f w)
    (inside : mem (Diagram e p₁ f' l₁) scene) (lab : Labelled (Diagram e p₁ f' l₁))
include pr book fr cm inside lab

theorem Projection.direct_turn (iy : mem y scene) (bad : Bad (Test J d) y)
    (step : Test J d (Diagram e p₁ f' l₁) y) :
    ∃ z x, Bad (Test J d) z ∧ mem z scene ∧ Labelled z ∧
      Project (Test J d) scene g h top z x ∧
        SimplePlay (prior J d) d (Diagram d' p₀ f l₀) x := by
  have ly := RunMove.labelled lab step
  obtain ⟨tgt,_,turn⟩ := RunMove.unpack.mp step
  have done₀ : (∃ x, Project (Test J d) scene g h top y x ∧
      SimplePlay (prior J d) d (Diagram d' p₀ f l₀) x) →
    ∃ z x, Bad (Test J d) z ∧ mem z scene ∧ Labelled z ∧
      Project (Test J d) scene g h top z x ∧
        SimplePlay (prior J d) d (Diagram d' p₀ f l₀) x := by
    rintro ⟨_,r,t⟩
    exact ⟨_,_,bad,iy,ly,r,t⟩
  have ne := (tag₁₂ A).symm
  rcases turn with ⟨_,_,_,_,q⟩|⟨v,b',_,q⟩
  · exact done₀ (pr.split_step s book fr (tag₀₁ A) inside lab tgt iy ly q (fun t => (ne t.1).elim))
  rcases pr.cover _ b'.1.1 with ⟨u,k⟩|⟨_,k⟩
  · have aux := pr.visible_turn s (y:=y) (K:=prior J d) (a:=d) (o:=tag₂ A) fr.closed fr.numbers
      k b' (fun t => ne t.1)
    rcases q with q|q
    · exact done₀ (aux (.inl (BareMove.unlocked (tag₀₁ A) ne q)) tgt)
    by_cases r : ∃ i x, Link f' i v x
    · exact done₀ (aux (.inr ⟨.inr r,q.2⟩) tgt)
    exact pr.detached_step s bk ba width₀ seal₀ length₀ ih book fr cm inside lab tgt iy bad k b'
      ly (fun _ _ t => r ⟨_,_,t⟩) q
  exact done₀ (pr.turn_step s book fr (tag₀₁ A) inside lab tgt iy ly b' q k (tag₂ A))

#print axioms Projection.direct_turn
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
