import OneYTruth.WeakTR.PortSiblingPrefix

/-! Actual sibling splitting in the last component leaves all earlier trees untouched, including every working mark. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Suffix.above (sf : Suffix D u d e) (h : D i j)
    (mo : IsOrd u) (o : IsOrd e) : Le u j := by
  rcases SetTree.Build.compare _ _ mo (member_ord o (sf.into h).2) with n|n|n
  · exact .inl n
  · exact .inr n
  exact (sf.lower h n).elim

variable {l₀' : Obj A}
variable (sep : Separate D u d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (left : Frame u p₄ W₂ l₀') (lim : Le u e)
    (orig : Preserved p₄ W₂ l₀' u p₁ f' l₁)
include sep src raw left lim orig

theorem Separate.divide {o : Obj A} (free₀ : o ≠ tag₁ A)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (cut : D x x') (q : Divide e p₁ f' l₁ x' m a y) (J : Class₂ A) (t : Obj A) :
    RightStep (RunMove J o t) (Diagram u p₄ W₂ l₀') (Diagram d p₀ f l₀) y := by
  obtain ⟨ex,_,g₁,_,_,_,_,_,rfl,b,edges,wd,lab⟩ := q
  have lg := (packed_iff s).mp b
  have rv := sibling_frame s raw ex lg wd lab edges
  have c := sep.exposed s src raw lim cut ex
  obtain ⟨_,g₀,e₀,l⟩ := layout s src.size lg.copies (sep.spine.ends cut).1
  obtain ⟨_,sm⟩ := l.addresses s
  have win := sep.spine.whole cut
  have col := sep.columns src raw
  obtain ⟨L₀,h,k⟩ := Twin.sibling_data s sm lg win raw col lab (fun _ _ _ a b => sep.label a b)
  obtain ⟨P₀,ed⟩ := sibling_edges s src sm cl nums
  obtain ⟨F₀,w⟩ := sibling_words s src sm
  have view := sibling_frame s src c sm w h ed
  have step : Divide d p₀ f l₀ x m a (Diagram e₀ P₀ F₀ L₀) :=
    ⟨c,_,_,_,_,_,_,_,rfl,(packed_iff s).mpr sm,ed,w,h⟩
  have upper := sep.suffix.above cut left.tree.ord raw.tree.ord
  have sf := Twin.suffix s sm lg win upper (fun _ _ t => sep.suffix.lower t) (by
    intro j n
    rcases sep.suffix.cover j n with q|⟨i,p⟩
    · exact .inl q
    exact .inr ⟨_,(sep.suffix.into p).1,p⟩)
  have r := sibling_prefix s raw lg edges wd lab
  have rep := Twin.sibling_spine s sm lg win src raw sep.spine ed edges
  refine ⟨_,RunMove.unpack.mpr ⟨Framed.unpack.mpr view,src,
    .inl ⟨_,_,_,fun n => (free₀ n.1).elim,step⟩⟩,?_⟩
  exact Separate.sum s (D:=Twin D g₀ g₁) ⟨sf,rep,fun a b => k _ _ _ a b,
    fun a b c => Twin.sibling_words s sm lg win src raw col w wd a b c⟩
    left view rv (Twin.limit s lg upper) (orig.trans lg r upper)

#print axioms Separate.divide

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
