import OneYTruth.WeakTR.PortProjectCopy

/-! Ordinary payments on the visible spine, with the lock restriction imposed at the target. -/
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


variable (pr : Projection J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (last₀ : D u u') (tip₀ : Bare d' p₁ l₁ u')
include pr cl nums last₀ tip₀

theorem Projection.real {o : Obj A} (q : RealMove o p₁ f' l₁ u' y) :
    ∃ z, Project J scene key out top y z ∧ Framed z ∧ RealMove o p₀ f l₀ u z := by
  obtain ⟨x',j,t,a,pay,target,ok,n,lst,t₀⟩ := q
  obtain ⟨_,g',_,_,lg,_,_,_,rfl,ed,wd,lab⟩ := t₀.unpack s lst
  have src := pr.vis
  have raw := pr.raw
  have col := pr.columns
  obtain ⟨x,p,cut⟩ := (col.links src raw last₀).mp target
  have l := col.lists src raw last₀ cut (fun _ _ _ q r => pr.spine.inj src.tree.ord q r) lst
  have v := (pr.spine.ends last₀).1
  have w := (pr.spine.ends last₀).2
  obtain ⟨_,g,_,_,_,_,_,sm,q,k,m,h⟩ := src.pay s cl nums p l
  have t₁ := (raw.input target lst).frame s lg wd lab raw ed
  have cw : CopyWindow D d d' p₁ x x' u u' :=
    ⟨cut,⟨_,tip₀.1,raw.path _ _ _ target⟩,.inr ⟨last₀,tip₀.1⟩⟩
  have win := cw.block pr
  have sp := Twin.bottom s sm lg win pr.spine src.tree last₀ q ed
  have r := cw.fixed s pr lg (.inr ⟨last₀,tip₀.1,ed⟩) (.inr (.inl ⟨_,wd⟩)) t₁ sm sp h
    m lab (fun a b c => Twin.built s sm lg win src raw col last₀ v w l.2.2.2 k wd a b c)
  refine ⟨_,r.code s,Framed.unpack.mpr h,_,_,_,_,col.can src raw last₀ pay,p,?_,n,l,
    _,_,_,_,_,l,(packed_iff s).mpr sm,_,_,_,rfl,q,k,m⟩
  exact fun t => ok ⟨t.1,(pr.root cut).mp t.2.1,t.2.2⟩

#print axioms Projection.real

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
