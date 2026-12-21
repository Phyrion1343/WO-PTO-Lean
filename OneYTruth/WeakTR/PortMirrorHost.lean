import OneYTruth.WeakTR.PortGraftTrace

/-! Parents, labels and unchanged columns in both kinds of attachment. -/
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


variable {host l₄ : Obj A}
variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D lib base host d p₀ f l₀ d' p₁ f' l₁)
    (end₀ : D u u') (tree : Preorder (lookup p₄) r)
    (sm : SumScale u r g e)
    (ed : GraftEdges p₀ p₄ u g p₂) (lab : GraftData l₀ l₄ u g e l₂)
    (wd : GraftWords f W₂ u g a h e W₀)
    (rt : Grafted L u' p₁ f' l₁ r p₄ l₄ e' p₃ W₁ l₃)
include src raw col end₀ tree sm ed lab wd rt

omit raw [Nonempty N] [Nonempty R] in
theorem Mirrored.join_hooks (sg : Single (Joined D (Offset g) L u)) :
    Hooks (Joined D (Offset g) L u) host p₂ p₃ := by
  have ord := tree.ord
  have orig := graft_preserved s sm ed lab wd
  have old {i v z} (p : D i v) (k : Le i u) :
      lookup p₁ v z ↔ (RootAt p₀ i ∧ z = host) ∨ ∃ j, lookup p₀ i j ∧ Joined D (Offset g) L u j z := by
    have m {y} (l : lookup p₀ i y) : mem y u :=
      k.down (member_ord src.tree.ord (col.ends end₀).1) (src.tree.back (col.ends p).1 l)
    rw [col.parent p]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨_,r,b⟩
      exact ⟨_,r,.inl ⟨m r,b⟩⟩
    rintro ⟨_,r,⟨_,b⟩|⟨_,b,_⟩⟩
    · exact ⟨_,r,b⟩
    exact ((offset_suffix s sm).lower b (m r)).elim
  rintro i v z (⟨k,t⟩|⟨j,t,q⟩)
  · rw [rt.same.parent ((col.lt t end₀).mp k),old t (.inl k)]
    simp only [RootAt,orig.parent k]
  rw [rt.parent q,old end₀ (.inr rfl),graft_root s sm tree ed t]
  constructor
  · rintro (⟨r,⟨b,n⟩|⟨_,a,b⟩⟩|⟨k,l,n⟩)
    · exact .inl ⟨⟨r,b⟩,n⟩
    · exact .inr ⟨_,(graft_parent s sm ord ed t).mpr (.inl ⟨r,a⟩),b⟩
    obtain ⟨_,p⟩ := sm.total _ (rt.suffix.into n).1
    exact .inr ⟨_,(graft_parent s sm ord ed t).mpr (.inr ⟨_,l,p⟩),.inr ⟨_,p,n⟩⟩
  rintro (⟨⟨r,b⟩,n⟩|⟨w,r,b⟩)
  · exact .inl ⟨r,.inl ⟨b,n⟩⟩
  rcases (graft_parent s sm ord ed t).mp r with ⟨r,k⟩|⟨j,l,n⟩
  · exact .inl ⟨r,.inr ⟨_,k,b⟩⟩
  obtain ⟨_,p⟩ := rt.suffix.total _ (sm.bound n).1
  obtain rfl := sg b (.inr ⟨_,n,p⟩)
  exact .inr ⟨_,l,p⟩


omit src raw [Nonempty N] [Nonempty R] in
theorem Mirrored.join_label (t : Joined D (Offset g) L u i v) (m : lookup l₂ i z) :
    lookup l₃ v z := by
  rcases t with ⟨k,t⟩|⟨_,t,q⟩
  · exact (rt.same.label ((col.lt t end₀).mp k)).mpr
      (col.label t (((graft_preserved s sm ed lab wd).label k).mp m))
  exact rt.label q ((graft_label s sm tree.ord lab t).mpr m)

omit raw tree sm ed lab wd rt in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.join_old (l : Le i u) (p : D i j)
    (t : lookup f i y) (q : lookup f' j z) :
    ∃ n, Word (zero A) n y ∧ Word (zero A) n z ∧
      Reflects (Joined D K L u) lib base y z := by
  obtain ⟨_,m,w,k⟩ := col.word p t q
  refine ⟨_,m,w,k.changeMap m ?_⟩
  rintro x v r ⟨_,h⟩
  exact .inl ⟨l.down (member_ord src.tree.ord (col.ends end₀).1)
    (src.prior _ _ _ ⟨_,t,h⟩).2,r⟩

#print axioms Mirrored.join_hooks

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
