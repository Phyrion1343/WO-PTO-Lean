import OneYTruth.WeakTR.PortDecode

/-! A private call can be mirrored either by the same table or by an already certified lower-port answer. -/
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


def Tender (J : Class₂ A) (a w j m v : Obj A) :=
  PrivateAt w j m v ∨ Le j a ∧ External J w j m v

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Tender.bound (h : Tender J a w j m v) : mem m j := by
  rcases h with ⟨_,u,_⟩|⟨_,u⟩
  · exact paid_bound (J:=J) (.inl u)
  exact u.2.2.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Tender.position (h : Tender J a w j m v) (q : Word (zero A) c w) : InPort j c := by
  rcases h with ⟨_,u,_⟩|⟨_,u⟩
  · exact paid_at (J:=J) (.inl u) q
  exact paid_at (.inr u) q

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.guards (p : Word (zero A) c w) (q : Word (zero A) c w')
    (t₀ : Facing (Change b t d r e) w w') (h : Guards w') : Guards w := by
  have ad : ∀ {i x}, Address w i x ↔ Address w' i x :=
    t₀.address (change_off _ _ _ _ _) p q
  constructor
  · intro i j x l u
    obtain ⟨_,v⟩ := h.1 _ _ _ (ad.mp l) u
    exact ⟨_,ad.mpr v⟩
  intro i m k a r' u
  obtain ⟨y,j,j',l⟩ := q.find (p.span u)
  rcases t₀ _ _ _ l.1 with v|v
  · obtain ⟨rfl,rfl,rfl⟩ := p.single _ _ _ _ _ _ _ u ⟨v,l.2⟩
    exact h.2 _ _ _ _ _ l
  obtain ⟨_,k',n⟩ := v _ l.2
  obtain rfl := p.unique k' ⟨_,_,u⟩
  rcases change_iff.mp n with ⟨e,_⟩|⟨e|e,_⟩|⟨e,_⟩ <;>
    exact (private_outer _ _ _ e).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.tender (p : Word (zero A) c w) (q : Word (zero A) c w')
    (cmp : Facing (Change b t d r e) w w') (h : Guards w') (n : WordAt b d r e)
    (x₀ : Accepted (Endorsed J) t d r e)
    (y₀ : ∀ m, InPort m b → Accepted (Endorsed J) t m m b)
    (choice : Tender K d w' j m v)
    (incl : ∀ k u, mem k d → K k u → J k u) :
    Tender J b w j m v := by
  have db := n.2.2.1.chain (n.2.2.2.1.chain n.2.2.2.2 n.1) n.1
  rcases choice with ⟨u,o,y⟩|⟨l,o⟩
  · obtain ⟨a,t',r',z,x,o',i,h',rfl⟩ := o
    rcases cmp _ _ _ o'.1 with j'|j'
    · exact .inl ⟨_,⟨_,_,_,_,_,⟨j',o'.2⟩,i,h',rfl⟩,y⟩
    have mark : Marked b t d r e w m a (privateName t' r') := j'
    have priv : Read w' j m (installed t' x) := ⟨_,_,_,_,_,o',i,h',rfl⟩
    obtain ⟨_,pos,lo,cert⟩ := mark.accepted n q h.2 o' priv x₀ y₀
    obtain ⟨_,v₀⟩ := mark.bounds n ((q.limits o'.1).2.2.ord q.finish) (q.limits o'.1).2.1
    have ab : Le a b := v₀.elim (fun r => r.2.2.chain n.2.2.2.2 n.1) And.right
    exact .inr ⟨o'.2.2.chain ab n.1,mark.letters o'.2,pos,lo,
      fun _ _ v => h.1.private_bound q o' _ _ ((cmp.address (change_off _ _ _ _ _) p q).mp v),
      cert _ y⟩
  exact .inr ⟨l.chain db n.1,(External.offers (cmp.external p q o)).external
    (incl _ _ (l.down n.left o.2.2.1) o.2.2.2.2)⟩

#print axioms Facing.tender

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
