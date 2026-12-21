import OneYTruth.WeakTR.PortHead

/-! The first position cannot request a lower port. All later positions retain their original name index. -/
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


variable (cmp : Facing (HeadChange b t d r) w w') (u₀ : Word (zero A) c w)
    (u₁ : Word (zero A) c w')
include cmp u₀ u₁
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem head_guards (h : Guards w') : Guards w := by
  have ad : ∀ {i x}, Address w i x ↔ Address w' i x :=
    cmp.address (head_off _ _ _ _) u₀ u₁
  constructor
  · intro i j x l u
    obtain ⟨_,v⟩ := h.1 _ _ _ (ad.mp l) u
    exact ⟨_,ad.mpr v⟩
  intro i m k a r' u
  obtain ⟨y,j,j',l⟩ := u₁.find (u₀.span u)
  rcases cmp _ _ _ l.1 with v|v
  · obtain ⟨rfl,rfl,rfl⟩ := u₀.single _ _ _ _ _ _ _ u ⟨v,l.2⟩
    exact h.2 _ _ _ _ _ l
  obtain ⟨_,k',n⟩ := v _ l.2
  obtain rfl := u₀.unique k' ⟨_,_,u⟩
  rcases n with n|⟨_,q⟩
  · rcases change_iff.mp n with ⟨e,_⟩|⟨e|e,_⟩|⟨e,_⟩ <;>
      exact (private_outer _ _ _ e).elim
  exact (private_outer _ _ _ (pair_split q).1).elim

omit cmp u₀ u₁ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem head_marked (h : ∀ i, Span m a i → ∃ x, AtPos w i x ∧ HeadChange b t d r i (pair x (privateName u v))) :
    Marked b t d r b w m a (privateName u v) := by
  intro i p
  obtain ⟨_,l,g|⟨_,q⟩⟩ := h i p
  · exact ⟨_,l,g⟩
  exact (private_outer _ _ _ (pair_split q).2).elim

omit u₀ u₁ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem head_letter (p : Letters w' j) (q : j ≠ tag₁ A) : Letters w j := by
  rcases p with h|h
  · obtain ⟨_,p,rfl|x|⟨m,_⟩⟩ := cmp.read h
    · exact .inl p
    · exact x.letters p
    exact (q m).elim
  obtain ⟨_,p,rfl|x|⟨m,_⟩⟩ := cmp.read h
  · exact .inr p
  · exact x.letters p
  exact (q m).elim

omit cmp u₀ u₁ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem head_pays (n : WordAt b d r b) (ih : Accepted (Endorsed J) t d r b)
    (stars : ∀ m, InPort m b → Accepted (Endorsed J) t m m b) :
    Pays (HeadChange b t d r) J (prior J d) d b := by
  intro w w' c j m v p q cmp h choice
  refine ⟨head_guards cmp p q h,?_⟩
  have same : ∀ {i x}, Address w i x ↔ Address w' i x :=
    Facing.address cmp (head_off _ _ _ _) p q
  rcases choice with ⟨_,⟨a,t',r',z,x,l,i,h',rfl⟩,y⟩|⟨k,o⟩
  · rcases cmp _ _ _ l.1 with j'|j'
    · exact .inl ⟨_,⟨_,_,_,_,_,⟨j',l.2⟩,i,h',rfl⟩,y⟩
    have mark := head_marked (b:=b) (d:=d) (r:=r) (t:=t) (w:=w) j'
    have priv : Read w' j m (installed t' x) := ⟨_,_,_,_,_,l,i,h',rfl⟩
    obtain ⟨_,pos,lo,cert⟩ := mark.accepted n q h.2 l priv ih stars
    obtain ⟨_,v₀⟩ := mark.bounds n ((q.limits l.1).2.2.ord q.finish) (q.limits l.1).2.1
    have ab : Le a b := v₀.elim (fun r => r.2.2) And.right
    exact .inr ⟨l.2.2.chain ab n.1,mark.letters l.2,pos,lo,
      fun _ _ v => h.1.private_bound q l _ _ (same.mp v),cert _ y⟩
  have ne : j ≠ tag₁ A := by
    rintro rfl
    have a := ((SetTree.successor _ _ _).mp o.2.2.1).resolve_left (SetTree.zero _ _)
    exact SetTree.irrefl _ (a ▸ o.2.1)
  exact .inr ⟨k.chain (n.2.2.1.chain n.2.2.2.1 n.1) n.1,head_letter cmp o.1 ne,
    o.2.1,o.2.2.1,fun _ _ v => o.2.2.2.1 _ _ (same.mp v),o.2.2.2.2.2⟩

#print axioms head_pays

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
