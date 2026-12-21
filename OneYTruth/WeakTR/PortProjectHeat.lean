import OneYTruth.WeakTR.PortRetag

/-! Visible heating, retaining all private histories and using the heated tables only on the cone. -/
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

theorem Projection.heat (q : HeatStep d' p₁ f' l₁ u' x' c y) (out₀ : Framed y) :
    ∃ z x, Project J scene key out top y z ∧ Framed z ∧ HeatStep d p₀ f l₀ u x c z := by
  obtain ⟨t,a,n,_,g',e',_,p₃,W₁,l₃,rfl,m₀,ed,wd,lab⟩ := q
  have lg := (packed_iff s).mp m₀
  have src := pr.vis
  have raw := pr.raw
  have col := pr.columns
  obtain ⟨x,p,cut⟩ := (col.links src raw last₀).mp (t.payment raw)
  have v := (pr.spine.ends last₀).1
  have w := (pr.spine.ends last₀).2
  have b := pr.bare s last₀ tip₀
  have inj := fun i j k (a : D i k) (b : D j k) => pr.spine.inj src.tree.ord a b
  have fire := col.firing s src raw pr.spine.low inj last₀ cut b t
  obtain ⟨e,g,_,_,p₂,W₀,l₂,sm,q,k,m,tab⟩ := src.heat s cl nums fire lg.copies
  have t₁ := Framed.unpack.mp out₀
  have cw : CopyWindow D d d' p₁ x x' u u' :=
    ⟨cut,⟨_,tip₀.1,raw.path _ _ _ (t.payment raw)⟩,.inr ⟨last₀,tip₀.1⟩⟩
  have win := cw.block pr
  have sp := Twin.bottom s sm lg win pr.spine src.tree last₀ q ed
  have words := fun {i j y z} (b : Twin D g g' i j) (l : lookup W₀ i y) (r : lookup W₁ j z) =>
    Twin.hot s sm lg win src raw col v w inj k wd b l r
  have view : Frame e p₂ W₀ l₂ := by
    refine sp.frame s tab t₁ words (fun _ _ t => k.closed s sm src v sp.all t) ?_ ?_
    · rintro _ _ _ ⟨_,_,_,l,r,b⟩ ⟨_,q⟩
      obtain ⟨_,h⟩ := pr.kind b ⟨_,(label_at lg lab r).mp q⟩
      exact ⟨_,(label_at sm m l).mpr h⟩
    rintro i ⟨_,h⟩
    obtain ⟨_,⟨_,_,_,l,_,s₀⟩⟩ := sp.all _ (tab.data.domain h)
    obtain ⟨_,r⟩ := (src.exitT (pr.spine.ends s₀).1 ⟨_,(label_at sm m l).mp h⟩).2.1
    exact ⟨_,(label_at sm m l).mpr r⟩
  have r := cw.fixed s pr lg (.inr ⟨last₀,tip₀.1,ed⟩) (.inr (.inr ⟨_,wd⟩)) t₁
    sm sp view m lab words
  exact ⟨_,_,r.code s,Framed.unpack.mpr view,fire,_,n,_,_,_,_,_,_,_,rfl,
    (packed_iff s).mpr sm,q,k,m⟩

#print axioms Projection.heat

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
