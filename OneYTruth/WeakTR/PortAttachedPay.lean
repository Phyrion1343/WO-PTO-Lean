import OneYTruth.WeakTR.PortAttachedEdges

/-! A payment within the last-child forest is a genuine step of the standalone game. -/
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

variable (sf : Suffix D u d e) (last₀ : D i z)
    (pack : Parcel D v d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
include sf last₀ pack src raw

variable (prefix₀ : Le u e) (host₀ : mem v u) (tip₀ : Bare e p₁ l₁ z)
    {o : Obj A} (free₀ : o ≠ tag₁ A)
include prefix₀ host₀ tip₀ free₀


theorem Parcel.real
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (q : RealMove o p₁ f' l₁ z y) (J : Class₂ A) (r : Obj A) :
    InternalStep (RunMove J o r) u v p₁ f' l₁ (Diagram d p₀ f l₀) y := by
  obtain ⟨x',j,t,a,pay,target,_,n,lst,t₀⟩ := q
  obtain ⟨_,g',_,_,lg,_,_,_,rfl,ed,wd,lab⟩ := t₀.unpack s lst
  have col := pack.columns src raw
  obtain ⟨x,p,cut⟩ := (col.links src raw last₀).mp target
  have l := col.lists src raw last₀ cut (fun _ _ _ q r => sf.injective src.tree.ord q r) lst
  have vi := (sf.into last₀).1
  have w := (sf.into last₀).2
  obtain ⟨d',g,_,_,p₂,W₀,l₂,sm,q,k,m,h⟩ := src.pay s cl nums p l
  have b := pack.bare sf last₀ tip₀ src raw (fun _ _ b a => pack.up s sf last₀ src raw b a)
  have u₀ := sf.above cut (prefix₀.ord raw.tree.ord) raw.tree.ord
  have u₁ := sf.above last₀ (prefix₀.ord raw.tree.ord) raw.tree.ord
  have win := sf.block src.tree.ord cut last₀
  have sf' := Twin.suffix s sm lg win u₀ (fun _ _ q => sf.lower q) (by
    intro j n
    rcases sf.cover j (raw.tree.ord.1 _ w _ n) with q|⟨i,p⟩
    · exact .inl q
    exact .inr ⟨_,(sf.lt p last₀).mpr n,p⟩)
  have same := preserved s lg raw.tree w ed wd lab
  have hook := Twin.hooks s sm lg win pack src.tree last₀ (src.path _ _ _ p)
    (u₀.down (member_ord raw.tree.ord (sf.into cut).2) host₀) q ed
  refine ⟨_,_,_,_,_,rfl,Twin.limit s lg u₀,same.replaced_before u₁
    (member_ord raw.tree.ord w) host₀,
    ⟨_,_,_,_,_,rfl,h,sf'.attach hook
      (fun _ _ _ a b => Twin.labels sm lg (fun _ _ _ a b => pack.label a b) m lab a b)
      (fun _ _ _ _ a b c => Twin.built s sm lg win src raw col last₀ vi w l.2.2.2 k wd a b c),sf'⟩,
    RunMove.unpack.mpr ⟨Framed.unpack.mpr h,src,.inr ⟨_,b,fun l => free₀ l.1,
      .inl (.inr (.inl ⟨_,_,_,_,col.can src raw last₀ pay,p,fun a => free₀ a.1,
        n,l,_,_,_,_,_,l,(packed_iff s).mpr sm,_,_,_,rfl,q,k,m⟩))⟩⟩⟩

#print axioms Parcel.real

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
