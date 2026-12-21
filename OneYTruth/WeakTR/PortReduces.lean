import OneYTruth.WeakTR.PortDirectTurn

/-! The formal-root comparison of §2.3. Freeze the actual states before building the common history order. -/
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

theorem history_simulation {P₀ : Obj A → Prop} (test : WRel J) (play : WRel L)
    (small : Wide P₀)
    (fr : Frozen J K d scene top good lib)
    (input : mem x scene) (lab : Labelled x) (frm : Framed x) (start : P₀ x)
    (next : ∀ x y, mem x scene → Labelled x → Project J scene g h top x y → P₀ y →
      ∀ z, mem z scene → Bad J z → J x z →
      ∃ u v, Bad J u ∧ mem u scene ∧ Labelled u ∧ Project J scene g h top u v ∧ P₀ v ∧ L y v)
    (bad : Bad J x) : Bad L x := by
  let H x y := mem x scene ∧ Labelled x ∧ Project J scene g h top x y ∧ P₀ y
  have low : WRel H := fun a b => (Defined.arithmetic s (a.mem (.const _ scene))).and
    ((labelled_low s a).and ((project_low s test scene g h top a b).and (small b)))
  have restricted : WRel (within J scene) := fun a b =>
    (Defined.arithmetic s (a.mem (.const _ scene))).and
      ((Defined.arithmetic s (b.mem (.const _ scene))).and (test a b))
  refine simulate s (J:=within J scene) (L:=H) restricted play low ?_
    ⟨input,lab,initial_project s frm,start⟩ ((fr.agrees _ input).mp bad)
  rintro x y ⟨m,k,p,t⟩ b
  obtain ⟨z,⟨_,r,q⟩,u⟩ := b.move s
  obtain ⟨_,_,b,n,l,p,h,f⟩ := next x y m k p t z r ((fr.agrees _ r).mpr u) q
  exact ⟨_,_,(fr.agrees _ n).mp b,⟨n,l,p,h⟩,f⟩

theorem formal_reduction (bk : Directory s a J) (ba : mem b a) (n : WordAt b d r b)
    (p : Sealed t d r b w) (length₀ : Word (zero A) b w)
    (ih : Accepted (Endorsed J) t d r b) : Reduces J d w := by
  intro x direct label bad
  have low : WRel (Test J d) := Test.low s (bk.wide s) d
  have plays : WRel (SimplePlay (prior J d) d) := RunMove.low s (bk.prior s d) (tag₂ A) d
  obtain ⟨scene,top,good,lib,m,fr⟩ := close s (K:=Test J d) (J:=prior J d) d x low (bk.prior s d)
  obtain ⟨_,_,g,_,h,_,book⟩ := Register.ledger s (J:=Test J d) low scene fr.ord
  have init : Framed x ∧ Common w x := by
    have q := direct
    obtain ⟨_,_,_,_,rfl,k,_⟩ := direct
    exact ⟨Framed.unpack.mpr k,Common.at_diagram.mpr q.common⟩
  refine history_simulation s (P₀:=Common w) (g:=g) (h:=h) low plays
    (fun b => common_def s (.const _ w) b) fr m label init.1 init.2 ?_ bad
  rintro x y l a ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,pr⟩ cm z iz bz step
  obtain ⟨_,_,b,m,l,k,u⟩ := pr.direct_turn s bk ba n p length₀ ih book fr
    (Common.at_diagram.mp cm) l a iz bz step
  exact ⟨_,_,b,m,l,k,cm.step s (tag₀₂ A).symm p.noReal u,u⟩

#print axioms formal_reduction
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
