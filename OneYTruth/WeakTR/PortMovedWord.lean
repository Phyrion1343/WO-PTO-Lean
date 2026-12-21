import OneYTruth.WeakTR.PortChangeCuts

/-! Word well-formedness and the comparison invariant under simultaneous changes of cuts and targets. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.word (t : Transport D K f g) (p : Word (zero A) d f)
    (n : IsFinite g) (o : CutsMap D d e) (h : Single K) (q : OnLetters K f) :
    Word (zero A) e g := by
  refine ⟨o.finish,(at_zero o.finish).symm,n,?_,?_,?_⟩
  · intro z u
    obtain ⟨_,m,a,b,x,a',b',y,rfl,rfl,l,v,_⟩ := (t _).mp u
    obtain ⟨_,r,w⟩ := p.limits m
    obtain ⟨_,v',u'⟩ := o.full _ w
    have le : Le b' e := o.single v' v ▸ u'
    have lt := o.lt w l v r
    exact ⟨_,_,_,rfl,(at_zero (member_ord (le.ord o.finish) lt)).symm,lt,le⟩
  · intro j z
    obtain ⟨i,h₀⟩ := o.onto j z
    obtain ⟨_,_,x,u⟩ := p.reads i h₀.1
    obtain ⟨y,m⟩ := q.full u.1
    obtain ⟨_,_,v⟩ := (t.read p h₀ o).mpr ⟨x,⟨_,_,u⟩,m⟩
    exact ⟨_,_,_,v⟩
  intro j a b x a' b' y l r
  have w : InPort j e := by
    obtain ⟨_,_,_,m,_,v,_⟩ := t.spec.mp l.1
    obtain ⟨_,v',h₀⟩ := o.full _ (p.limits m).2.2
    have r := o.single v' v
    rw [r] at h₀
    have a₀ := member_ord (l.2.2.ord (h₀.ord o.finish)) l.2.1
    exact ⟨Le.up (Or.symm (at_zero a₀))
      (l.2.2.ord (h₀.ord o.finish)) l.2.1,l.2.2.chain h₀ o.finish⟩
  obtain ⟨i,v⟩ := o.onto j w
  obtain ⟨_,_,_,m,v₁,v₂,v₃⟩ := (t.part p v).mp l
  obtain ⟨_,_,_,m',v₁',v₂',v₃'⟩ := (t.part p v).mp r
  obtain ⟨rfl,rfl,rfl⟩ := p.single _ _ _ _ _ _ _ m m'
  exact ⟨o.single v₁ v₁',o.single v₂ v₂',v₃.single v₃' h⟩

def Stays (D : Class₂ A) (g : Obj A) :=
  ∀ a b x, mem (triple a b x) g → (∀ y, x ≠ Addr y) → D a a ∧ D b b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.transport (c : Facing L f g) (n : OffReal L)
    (u : Transport D K f f') (w : Transport D K g g') (s₀ : Single D)
    (k₀ : Stays D g) (h₀ : Stays D f) (g₀ : Word d e g) : Facing L f' g' := by
  intro a b y l
  obtain ⟨i,j,z,m,p,q,h⟩ := w.spec.mp l
  rcases c _ _ _ m with v|v
  · exact .inl (u.spec.mpr ⟨_,_,_,v,p,q,h⟩)
  have e : ∃ k, Span i j k := ⟨_,(g₀.limits m).2.1,.inr rfl⟩
  · obtain ⟨k,d⟩ := e
    obtain ⟨_,_,r⟩ := v _ d
    have off := fun x => (n _ _ _ r x).2
    obtain ⟨m₁,m₂⟩ := k₀ _ _ _ m off
    obtain rfl := s₀ m₁ p
    obtain rfl := s₀ m₂ q
    obtain rfl := h.off off
    refine .inr ?_
    intro k d
    obtain ⟨x,⟨i',j',z⟩,r⟩ := v _ d
    have off' := fun a => (n _ _ _ r a).1
    obtain ⟨t₁,t₂⟩ := h₀ _ _ _ z.1 off'
    exact ⟨_,⟨_,_,u.spec.mpr ⟨_,_,_,z.1,t₁,t₂,.inr ⟨off',rfl⟩⟩,z.2⟩,r⟩

#print axioms Transport.word
#print axioms Facing.transport
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
