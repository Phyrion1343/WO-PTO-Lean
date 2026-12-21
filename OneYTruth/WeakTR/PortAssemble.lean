import OneYTruth.WeakTR.PortMakeGraph

/-! Assembly in the preorder enumeration. The lookup equation recovers the column assigned to each of the copy tiles. -/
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

def ValueAt (f g h t x u v z : Obj A) :=
  ∃ k i, lookup g (pair k i) v ∧ Column f h t x u k i z

theorem value_low (f g h t x u : Obj A) : WRel (ValueAt f g h t x u) := by
  intro X Γ v z a b
  refine exObj s ?_
  intro Y Δ π m k w
  refine exObj s ?_
  intro Z Θ ρ n i l
  let r := (m.trans n).ground B
  let c := w.comp (n.ground B)
  exact (Defined.arithmetic s ((Expr.const _ g).entry (c.pair l) (a.comp r))).and
    (column_low s (.const _ _) (.const _ _) (.const _ _) (.const _ _) (.const _ _) c l (b.comp r))

variable (p₀' : Input f d x u j a t) (r₀ : AddressMap x u a b g e h)
include p₀' r₀

theorem Input.onDomain : MapOn (ValueAt f g h t x u) e := by
  intro i l
  obtain ⟨_,y⟩ := (r₀.pos.onto _).mp l
  obtain ⟨k,c,rfl,z,m,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain y)
  obtain ⟨w,q⟩ := p₀'.column s r₀ z m
  refine ⟨w,⟨_,_,y,q⟩,?_⟩
  rintro v ⟨_,_,p,r⟩
  obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order p y)
  exact r.unique p₀'.words p₀'.cuts q

theorem Input.assemble :
    ∃ f', IsFinite f' ∧ Exact (ValueAt f g h t x u) e f' :=
  graph s (D:=ValueAt f g h t x u) (value_low s _ _ _ _ _ _)
    (finite_num s r₀.size) (p₀'.onDomain s r₀)

variable (z₀ : Exact (ValueAt f g h t x u) e f')
include z₀

omit p₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem assembled (l : lookup g (pair k i) v) :
    lookup f' v w ↔ Column f h t x u k i w := by
  rw [z₀.get]
  constructor
  · rintro ⟨_,_,_,y,p⟩
    obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order l y)
    exact p
  exact fun p => ⟨(r₀.pos.onto _).mpr ⟨_,l⟩,_,_,l,p⟩

theorem Input.hasWords : HasWords f' e := by
  refine ⟨fun _ _ _ a b => z₀.single (p₀'.onDomain s r₀) a b,?_⟩
  intro i v m
  obtain ⟨n,k,y,r,p⟩ := z₀.get.mp m
  obtain ⟨q,l,_⟩ := r₀.coordinates r
  obtain ⟨w,o⟩ := p₀'.all _ l
  obtain ⟨_,c,g⟩ := p₀'.words.2 _ _ o
  obtain ⟨_,u',t⟩ := p₀'.build s r₀ q l o g
  obtain rfl := p.unique p₀'.words p₀'.cuts t
  exact ⟨n,_,u'⟩

omit p₀' [Nonempty R] in
theorem original_word (l : mem i u) (m : lookup f i w) : lookup f' i w :=
  (assembled r₀ z₀ (r₀.initial s l)).mpr (.inl ⟨rfl,m⟩)

#print axioms Input.assemble
#print axioms Input.hasWords
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
