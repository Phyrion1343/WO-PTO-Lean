import OneYTruth.WeakTR.PortAppendSuffix

/-! The new roots inherit the bottom parent of the issuer. Internal template edges shift by the offset. -/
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

variable (sm : SumScale u r g e) (lg : SumScale u' r g' e') (ord : IsOrd r)
    (src : Frame d p₀ f l₀) (col : Columns D d f l₀ d' f' l₁)
    (end₀ : D u u') (lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w))
include sm lg ord src col end₀ lt
variable {l₄ : Obj A}
variable (ed : GraftEdges p₀ p₄ u g p₂) (lab : GraftData l₀ l₄ u g e l₂)
    (wd : GraftWords f W₂ u g a h e W₀)
    (ed' : GraftEdges p₁ p₄ u' g' p₃) (lab' : GraftData l₁ l₄ u' g' e' l₃)
    (wd' : GraftWords f' W₂ u' g' a h' e' W₁)
include ed lab wd ed' lab' wd'

omit lt in
theorem AppendMap.spine (sp : Spine D d p₀ d' p₁) :
    Spine (AppendMap D u g g') e p₂ e' p₃ := by
  have lt : ∀ i j v w, D i v → D j w → (mem i j ↔ mem v w) := fun _ _ _ _ a b => sp.lt a b
  have sg := AppendMap.single s sm lg ord col
  have orig := graft_preserved s sm ed lab wd
  have orig' := graft_preserved s lg ed' lab' wd'
  refine ⟨appendMap_low s sp.low _ _ _,sg,fun t => AppendMap.ends sm lg end₀ lt t,
    AppendMap.all s sm lg src col end₀,fun t q => AppendMap.less sm lg end₀ lt t q,?_⟩
  have old {i v z} (p : D i v) (k : Le i u) :
      lookup p₁ v z ↔ ∃ j, lookup p₀ i j ∧ AppendMap D u g g' j z := by
    have m {y} (l : lookup p₀ i y) : mem y u :=
      k.down (member_ord src.tree.ord (sp.ends end₀).1) (src.tree.back (sp.ends p).1 l)
    rw [sp.parent p]
    constructor
    · rintro ⟨_,r,b⟩
      exact ⟨_,r,.inl ⟨m r,b⟩⟩
    rintro ⟨_,r,⟨_,b⟩|⟨_,b,_⟩⟩
    · exact ⟨_,r,b⟩
    exact ((offset_suffix s sm).lower b (m r)).elim
  rintro i v z (⟨k,t⟩|⟨j,t,q⟩)
  · rw [orig'.parent ((sp.lt t end₀).mp k),old t (.inl k)]
    exact exists_congr fun y => and_congr (orig.parent k).symm Iff.rfl
  rw [graft_parent s lg ord ed' q,old end₀ (.inr rfl)]
  constructor
  · rintro (⟨r,_,a,b⟩|⟨k,l,n⟩)
    · exact ⟨_,(graft_parent s sm ord ed t).mpr (.inl ⟨r,a⟩),b⟩
    obtain ⟨_,p⟩ := sm.total _ (lg.bound n).1
    exact ⟨_,(graft_parent s sm ord ed t).mpr (.inr ⟨_,l,p⟩),.inr ⟨_,p,n⟩⟩
  rintro ⟨y,r,b⟩
  rcases (graft_parent s sm ord ed t).mp r with ⟨r,k⟩|⟨j,l,n⟩
  · exact .inl ⟨r,_,k,b⟩
  obtain ⟨_,p⟩ := lg.total _ (sm.bound n).1
  obtain rfl := sg b (.inr ⟨_,n,p⟩)
  exact .inr ⟨_,l,p⟩

omit src col [Nonempty N] [Nonempty R] in
theorem AppendMap.labels (label : ∀ i v z, D i v → lookup l₀ i z → lookup l₁ v z)
    (t : AppendMap D u g g' i v) (m : lookup l₂ i z) : lookup l₃ v z := by
  rcases t with ⟨k,t⟩|⟨_,t,q⟩
  · exact ((graft_preserved s lg ed' lab' wd').label ((lt _ _ _ _ t end₀).mp k)).mpr
      (label _ _ _ t (((graft_preserved s sm ed lab wd).label k).mp m))
  exact (graft_label s lg ord lab' q).mp ((graft_label s sm ord lab t).mpr m)

#print axioms AppendMap.spine

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
