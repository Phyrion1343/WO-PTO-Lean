import OneYTruth.WeakTR.PortSeparateLow

/-! Restricting a disjoint concatenation at an actual final leaf. No reset writes to an earlier sibling. -/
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

omit left lim orig in
theorem Separate.bare : Bare d p₀ l₀ i := by
  refine ⟨sep.spine.last src.tree last₀ tip₀.1,?_⟩
  intro j p
  have n := p.inside (sep.spine.ends last₀).1 src.tree.inside
  obtain ⟨w,m⟩ := sep.spine.all _ n
  obtain ⟨_,k,l⟩ := src.mark n
  have eq := MarkAt.unique raw.data.single ⟨_,sep.label m l⟩
    (tip₀.2 _ (sep.spine.up s src.tree raw.tree last₀ m p))
  exact eq ▸ (show MarkAt l₀ j _ from ⟨k,l⟩)

theorem Separate.trim
    (pv : Exact (lookup p₀) i p₂) (pw : Exact (lookup p₁) z p₃)
    (vis : Frame i p₂ W₀ l₂) (tgt : Frame z p₃ W₁ l₃)
    (vw₀ : Exact (lookup f) i W₀) (rw₀ : Exact (lookup f') z W₁)
    (vl₀ : TrimLabels p₀ l₀ i m l₂) (rl₀ : TrimLabels p₁ l₁ z m l₃) :
    SumOf (Diagram u p₄ W₂ l₀') (Diagram i p₂ W₀ l₂) (Diagram z p₃ W₁ l₃) := by
  have n : Le u z := by
    rcases SetTree.Build.compare _ _ (lim.ord raw.tree.ord) tgt.tree.ord with t|t|t
    · exact .inl t
    · exact .inr t
    exact (sep.suffix.lower last₀ t).elim
  have sp := sep.spine.shorter s last₀ src.tree pv pw
  have sf := sep.suffix.shorter s last₀ src.tree.ord raw.tree.ord
  have v := sep.bare s src raw last₀ tip₀
  refine Separate.sum s (D:=Short D i) ⟨sf,sp,?_,?_⟩ left vis tgt n
    ⟨fun t => (pw.before _ _ (n.down tgt.tree.ord t)).symm.trans (orig.parent t),
     fun t => (rw₀.before _ _ (n.down tgt.tree.ord t)).symm.trans (orig.word t),?_⟩
  · intro j w x r p
    obtain ⟨_,_,g⟩ := vis.mark r.1
    obtain rfl := vis.data.single p g
    have h := (sp.ends r).2
    by_cases a : lookup p₀ i j
    · obtain ⟨_,l⟩ := vl₀.reset src v a
      obtain ⟨rfl,rfl⟩ := pair_split (vis.data.single g l)
      have z := (sep.spine.parent last₀).mpr ⟨_,a,r.2⟩
      obtain ⟨_,y⟩ := rl₀.reset raw tip₀ z
      obtain ⟨_,q⟩ := (vl₀.kind r.1).mpr ⟨_,g⟩
      obtain ⟨_,t⟩ := (rl₀.kind h).mp ⟨_,sep.label r.2 q⟩
      rw [(pair_split (tgt.data.single t y)).1]
      exact y
    have a' : ¬ lookup p₁ z w := by
      intro t
      obtain ⟨_,y,c⟩ := (sep.spine.parent last₀).mp t
      exact a (sep.spine.inj src.tree.ord c r.2 ▸ y)
    exact (rl₀.keep raw h a').mpr (sep.label r.2 ((vl₀.keep src r.1 a).mp g))
  · intro j w x y r b c
    have a := (vw₀.get.mp b).2
    exact src.shrink v.1.1 r.1 a (sep.word r.2 a (rw₀.get.mp c).2)
  intro j w t
  have ne : ¬lookup p₁ z j := by
    intro h
    obtain ⟨_,_,l⟩ := (sep.spine.parent last₀).mp h
    exact sep.suffix.lower l t
  exact (rl₀.keep raw (n.down tgt.tree.ord t) ne).trans (orig.label t)

#print axioms Separate.trim

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
