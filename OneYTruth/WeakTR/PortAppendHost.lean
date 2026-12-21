import OneYTruth.WeakTR.PortAttachedHeat

/-! If the issuer was attached directly to the host, its replacement roots remain attached there. -/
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


omit [Nonempty N] [Nonempty R] in
theorem graft_root (sm : SumScale u r g e) (tree : Preorder (lookup p₄) r)
    (ed : GraftEdges p₀ p₄ u g p₂) (t : Offset g i v) :
    RootAt p₂ v ↔ RootAt p₄ i ∧ RootAt p₀ u := by
  have ord := tree.ord
  constructor
  · intro n
    have h : RootAt p₄ i := by
      intro j p
      obtain ⟨_,l⟩ := sm.total _ (tree.inside _ _ (sm.bound t).1 p)
      exact n _ ((graft_parent s sm ord ed t).mpr (.inr ⟨_,p,l⟩))
    exact ⟨h,fun _ q => n _ ((graft_parent s sm ord ed t).mpr (.inl ⟨h,q⟩))⟩
  rintro ⟨a,b⟩ z p
  rcases (graft_parent s sm ord ed t).mp p with ⟨_,q⟩|⟨_,q,_⟩
  · exact b _ q
  exact a _ q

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

omit lt ord [Nonempty N] [Nonempty R] in
theorem AppendMap.hooks (sp : Parcel D y d p₀ f l₀ d' p₁ f' l₁)
    (tree : Preorder (lookup p₄) r) : Hooks (AppendMap D u g g') y p₂ p₃ := by
  have ord := tree.ord
  have sg := AppendMap.single s sm lg ord col
  have orig := graft_preserved s sm ed lab wd
  have orig' := graft_preserved s lg ed' lab' wd'
  have old {i v z} (p : D i v) (k : Le i u) :
      lookup p₁ v z ↔ (RootAt p₀ i ∧ z = y) ∨ ∃ j, lookup p₀ i j ∧ AppendMap D u g g' j z := by
    have m {y} (l : lookup p₀ i y) : mem y u :=
      k.down (member_ord src.tree.ord (sp.ends end₀).1) (src.tree.back (sp.ends p).1 l)
    rw [sp.parent p]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨_,r,b⟩
      exact ⟨_,r,.inl ⟨m r,b⟩⟩
    rintro ⟨_,r,⟨_,b⟩|⟨_,b,_⟩⟩
    · exact ⟨_,r,b⟩
    exact ((offset_suffix s sm).lower b (m r)).elim
  rintro i v z (⟨k,t⟩|⟨j,t,q⟩)
  · rw [orig'.parent ((sp.lt t end₀).mp k),old t (.inl k)]
    simp only [RootAt,orig.parent k]
  rw [graft_parent s lg ord ed' q,old end₀ (.inr rfl),graft_root s sm tree ed t]
  constructor
  · rintro (⟨r,⟨b,n⟩|⟨_,a,b⟩⟩|⟨k,l,n⟩)
    · exact .inl ⟨⟨r,b⟩,n⟩
    · exact .inr ⟨_,(graft_parent s sm ord ed t).mpr (.inl ⟨r,a⟩),b⟩
    obtain ⟨_,p⟩ := sm.total _ (lg.bound n).1
    exact .inr ⟨_,(graft_parent s sm ord ed t).mpr (.inr ⟨_,l,p⟩),.inr ⟨_,p,n⟩⟩
  rintro (⟨⟨r,b⟩,n⟩|⟨w,r,b⟩)
  · exact .inl ⟨r,.inl ⟨b,n⟩⟩
  rcases (graft_parent s sm ord ed t).mp r with ⟨r,k⟩|⟨j,l,n⟩
  · exact .inl ⟨r,.inr ⟨_,k,b⟩⟩
  obtain ⟨_,p⟩ := lg.total _ (sm.bound n).1
  obtain rfl := sg b (.inr ⟨_,n,p⟩)
  exact .inr ⟨_,l,p⟩

#print axioms AppendMap.hooks

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
