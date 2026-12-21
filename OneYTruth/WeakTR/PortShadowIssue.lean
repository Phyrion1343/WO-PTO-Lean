import OneYTruth.WeakTR.PortShadowBody

/-! First issuance projects to delta at the actual bottom parent. -/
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

variable {arity hist : Obj A}
variable (pr : Shadow lib base (Test J (tag₁ A)) D hist g h top d p₀ f l₀ e p₁ f' l₁)
    (book : Register.Ledger (Test J (tag₁ A)) K hist b g t top h c)
    (hs : Histories J (Test J (tag₁ A)) lib base scene hist)
    (bk : Directory s a J) (one : mem (tag₁ A) a)
    (tgt : Framed y) (inside : mem y scene) (ztop : mem (zero A) top)
include pr book hs bk one tgt inside ztop

theorem Shadow.issued (last₀ : D i v) (tip₀ : Bare e p₁ l₁ v) (parent₀ : lookup p₁ v w)
    (app : FirstBody J lib base p₁ f' l₁ v w y) :
    ∃ z, Shadowed lib base (Test J (tag₁ A)) hist g h top y z ∧
      StaticMove (Diagram d p₀ f l₀) z := by
  obtain ⟨j,p,r⟩ := (pr.spine.parent last₀).mp parent₀
  have q := pr.bare s last₀ tip₀
  obtain ⟨_,⟨_,_,_,rfl,x,b₀,c₀⟩,h₀⟩ := pr.vis.erase s q.1.1
  obtain ⟨_,⟨_,_,_,rfl,x',b₁,c₁⟩,h₁⟩ := pr.raw.erase s tip₀.1.1
  have vis := Framed.unpack.mp h₀
  have raw := Framed.unpack.mp h₁
  have trim := pr.trim s last₀ tip₀ x x' vis raw b₀ b₁
    (.inl ⟨rfl,c₀⟩) (.inl ⟨rfl,c₁⟩)
  have left₀ : Short D i j w := ⟨pr.vis.tree.back q.1.1 p,r⟩
  have old := pr.fresh s last₀ tip₀.1 x x' vis raw left₀ p
  obtain ⟨_,_,_,tgtL,_,rfl,l,t₁,en,cert⟩ := app
  have tgt := Framed.unpack.mp tgt
  have d := (t₁.from_erase x' b₁ c₁).replaced (old.host left₀)
  obtain ⟨_,mem₀,entry,end₁⟩ := hs.start inside l (old.host left₀) cert en
  have good₀ := ((bk.entry s one).mp entry).2
  have new₀ := old.replace_mirror s trim.spine vis.tree raw.tree tgt.tree left₀ d.parent l end₁
  obtain ⟨m,rc,_⟩ := end₁.start s book new₀ ztop good₀ mem₀
  obtain ⟨_,⟨_,_,_,rfl,x₀,u₀,k₀⟩,fr⟩ := pr.vis.delta s q.1.1 m
  obtain rfl := x.unique x₀
  obtain rfl := b₀.unique u₀
  have neq : i ≠ zero A := by
    rintro rfl
    exact SetTree.zero _ _ (pr.vis.tree.back q.1.1 p)
  refine ⟨_,?_,StaticMove.unpack.mpr ⟨fr,pr.vis,
    .inr ⟨_,q,neq,.inr ⟨m,_,_,_,rfl,x₀,u₀,k₀⟩⟩⟩⟩
  have h : MarkAt tgtL w (zero A) := by
    obtain ⟨_,h⟩ := tip₀.parent parent₀
    exact ⟨_,(t₁.label (old.host left₀)).mpr h⟩
  exact (trim.replace s old left₀ tgt new₀ d (Framed.unpack.mp fr)
    (DeltaLabels.on_prefix pr.vis p c₀ k₀) h rc).code s

#print axioms Shadow.issued
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
