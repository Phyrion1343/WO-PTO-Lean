import OneYTruth.WeakTR.PortAppendWords

/-! Disjoint-sum simulation of private and external issues. -/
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

variable {l₀' : Obj A}
variable (sep : Separate D u d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (left : Frame u p₄ W₂ l₀') (lim : Le u e)
    (orig : Preserved p₄ W₂ l₀' u p₁ f' l₁)
include sep src raw left lim orig

variable (last₀ : D i z) (tip₀ : Bare e p₁ l₁ z)
include last₀ tip₀


omit lim in
theorem Separate.act {o : Obj A} (free₀ : o ≠ tag₁ A)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (q : Act J o a p₁ f' l₁ z y) (out₀ : Framed y) :
    RightStep (RunMove J o a) (Diagram u p₄ W₂ l₀') (Diagram d p₀ f l₀) y := by
  obtain ⟨awake,_,j,m,_,p,h,r,n,_,_,_,_,g',e',_,p₃,W₁,l₃,rfl,tmp,t,p',rfl,
    ed',lab',wd'⟩ := q
  obtain rfl := raw.full.single p p'
  have lg := scale_iff.mp t
  have col := sep.columns src raw
  have v := (sep.spine.ends last₀).1
  have w := (sep.spine.ends last₀).2
  have b := sep.bare s src raw last₀ tip₀
  obtain ⟨_,k⟩ := src.word v
  obtain ⟨_,len,q⟩ := src.words.2 _ _ k
  obtain ⟨guard,tender⟩ := col.request s src last₀ k p h n
  have lim₀ : Le m len := .inl (Le.down (tender.position q).2 q.finish tender.bound)
  obtain ⟨_,inst⟩ := install s src v tmp cl nums k q lim₀
  have step := inst
  obtain ⟨_,_,_,_,g,d',_,p₂,W₀,l₂,eq,_,t₀,k',rfl,ed,lab,wd⟩ := inst
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain rfl := src.full.single k k'
  have sm := scale_iff.mp t₀
  have tab := graft_tables s src v tmp sm ed lab wd q lim₀
  have t₁ := Framed.unpack.mp out₀
  have u₁ := sep.suffix.above last₀ left.tree.ord raw.tree.ord
  have ord := tmp.2.2.1.tree.ord
  have sf := AppendMap.suffix s sm lg ord src col last₀ raw.tree.ord sep.suffix u₁
  have lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w) := fun _ _ _ _ a b => sep.spine.lt a b
  have rel : Separate (AppendMap D i g g') u d' p₂ W₀ l₂ e' p₃ W₁ l₃ :=
    ⟨sf,AppendMap.spine s sm lg ord src col last₀ ed lab wd ed' lab' wd' sep.spine,
      fun a b => AppendMap.labels s sm lg ord last₀ lt ed lab wd ed' lab' wd'
        (fun _ _ _ a b => sep.label a b) a b,
      fun a b c => AppendMap.words s sm lg src col last₀ lt ed lab wd ed' lab' wd' tmp k p a b c⟩
  have h₀ := (rel.pull (fun _ _ l => wd.closed sm src k sf.total l)).frame s tab t₁
  refine ⟨_,RunMove.unpack.mpr ⟨Framed.unpack.mpr h₀,src,
    .inr ⟨_,b,fun l => free₀ l.1,.inr ⟨col.awake src raw last₀ awake,_,_,_,_,k,guard,
      col.may src raw last₀ r,tender,step⟩⟩⟩,?_⟩
  have same := graft_preserved s lg ed' lab' wd'
  refine rel.sum s left h₀ t₁ (u₁.chain lg.start lg.ord) ?_
  exact ⟨fun t => (same.parent (u₁.down (member_ord raw.tree.ord w) t)).trans (orig.parent t),
    fun t => (same.word (u₁.down (member_ord raw.tree.ord w) t)).trans (orig.word t),
    fun t => (same.label (u₁.down (member_ord raw.tree.ord w) t)).trans (orig.label t)⟩

#print axioms Separate.act

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
