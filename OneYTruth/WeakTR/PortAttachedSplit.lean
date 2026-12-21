import OneYTruth.WeakTR.PortAttachedAct

/-! Splitting a marked tree within the hidden suffix copies its host edge and every internal parent. -/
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

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win

omit [Nonempty R] in
theorem Twin.sibling_hooks (src : Frame u p₀ f l₀) (raw : Frame u' p₁ f' l₁)
    (sp : Parcel D y u p₀ f l₀ u' p₁ f' l₁) (before : mem y x')
    (l : SiblingEdges p₀ g h p₂) (r : SiblingEdges p₁ g' h' p₃) :
    Hooks (Twin D g g') y p₂ p₃ := by
  rintro v w z ⟨k,i,j,p,q,b⟩
  have t := (sm.coordinates p).1
  have root : RootAt p₂ v ↔ RootAt p₀ i := by
    unfold RootAt
    rw [Encodes.eq l]
    constructor
    · intro n x a
      obtain ⟨_,g⟩ := sm.full t (src.tree.inside _ _ (sp.ends b).1 a)
      exact n _ ⟨_,_,_,p,a,g⟩
    intro n x a
    obtain ⟨_,g,_⟩ := (sibling_iff s src sm (sm.origin s p)).mp a
    exact n _ g
  rw [Encodes.eq r,sibling_iff s raw lg (lg.origin s q),root]
  constructor
  · rintro ⟨_,edge,m⟩
    rcases (sp.parent b).mp edge with ⟨n,rfl⟩|⟨_,a,c⟩
    · exact .inl ⟨n,lg.single _ m (lg.fixed t before)⟩
    obtain ⟨_,d⟩ := sm.full t (sp.ends c).1
    refine .inr ⟨_,?_,Twin.copy s sm lg win c d m⟩
    rw [Encodes.eq l]
    exact ⟨_,_,_,p,a,d⟩
  rintro (⟨n,rfl⟩|⟨_,a,m⟩)
  · exact ⟨_,(sp.parent b).mpr (.inl ⟨n,rfl⟩),lg.fixed t before⟩
  rw [Encodes.eq l,sibling_iff s src sm (sm.origin s p)] at a
  obtain ⟨y,r,t⟩ := a
  obtain ⟨y',c⟩ := sp.all _ (src.tree.inside _ _ (sp.ends b).1 r)
  exact ⟨_,(sp.parent b).mpr (.inr ⟨_,r,c⟩),Twin.forward s sm lg win c t m⟩

omit sm lg win in
theorem Parcel.exposed (sf : Suffix D u d e) (last₀ : D i z)
    (pack : Parcel D v d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁) (lim : Le u e)
    (host : mem v u) (q : Exposed e p₁ l₁ z m) : Exposed d p₀ l₀ i m := by
  obtain ⟨⟨w,l,r⟩,x,m',h⟩ := q
  have n : ¬ mem w u := fun k =>
    sf.lower last₀ (Le.up (l.2 _ (sf.into last₀).2) (lim.ord raw.tree.ord) k)
  obtain ⟨a,b⟩ := (sf.cover w l.1).resolve_left n
  have col := pack.columns src raw
  have view := pack.pull (sf.no_host (lim.ord raw.tree.ord) host)
    (fun _ _ k => col.on src k)
  have label {j t m} (p : D j t) (k : MarkAt l₁ t m) : MarkAt l₀ j m := by
    obtain ⟨_,y⟩ := k
    exact ⟨_,view.label_back src.tables raw p y⟩
  refine ⟨⟨_,sf.last b src.tree.ord l,view.path s src.tables raw b last₀ r⟩,
    label last₀ x,m',?_⟩
  intro j x k
  obtain ⟨_,p⟩ := pack.all _ (x.inside (pack.ends last₀).1 src.tree.inside)
  exact label p (h _ (pack.up s sf last₀ src raw p x)
    (by rintro rfl; exact k (sf.injective src.tree.ord p last₀)))

#print axioms Twin.sibling_hooks
#print axioms Parcel.exposed

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
