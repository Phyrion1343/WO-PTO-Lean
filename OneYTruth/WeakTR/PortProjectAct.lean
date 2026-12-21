import OneYTruth.WeakTR.PortProjectGraft

/-! Reading a visible port and installing the returned template commutes with projection. -/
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

theorem Projection.act {o : Obj A} (q : Act K o a p₁ f' l₁ u' y) (out₀ : Framed y) :
    ∃ z, Project J scene key out top y z ∧ Framed z ∧ Act K o a p₀ f l₀ u z := by
  have src := pr.vis
  have raw := pr.raw
  obtain ⟨awake,_,j,m,_,p,h,r,n,_,_,_,_,g',e',_,p₃,W₁,l₃,rfl,tmp,t,p',rfl,
    ed',lab',wd'⟩ := q
  obtain rfl := raw.full.single p p'
  have lg := scale_iff.mp t
  have col := pr.columns
  have v := (pr.spine.ends last₀).1
  obtain ⟨_,k⟩ := src.word v
  obtain ⟨_,len,q⟩ := src.words.2 _ _ k
  obtain ⟨guard,tender⟩ := col.request s src last₀ k p h n
  have lim₀ : Le m len := .inl (Le.down (tender.position q).2 q.finish tender.bound)
  obtain ⟨_,inst⟩ := install s src v tmp cl nums k q lim₀
  have step := inst
  obtain ⟨_,_,_,_,g,e,_,p₂,W₀,l₂,eq,_,t₀,k',rfl,ed,lab,wd⟩ := inst
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain rfl := src.full.single k k'
  have sm := scale_iff.mp t₀
  have tab := graft_tables s src v tmp sm ed lab wd q lim₀
  have b := pr.graft s last₀ tip₀.1 sm lg tmp.2.2.1.tree.ord ed lab wd ed' lab' wd'
    tmp k p tab (Framed.unpack.mp out₀)
  exact ⟨_,b.code s,Framed.unpack.mpr b.vis,col.awake src raw last₀ awake,_,_,_,_,
    k,guard,col.may src raw last₀ r,tender,step⟩

#print axioms Projection.act

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
