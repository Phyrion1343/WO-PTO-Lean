import OneYTruth.WeakTR.PortMimic

/-! In a B answer all altered letters come from original formal positions. No entry of the auxiliary star table is needed. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Primary.description (p : Primary t d r e i (pair x y)) :
    x = formal A ∧ ((y = formal A ∧ Le i d) ∨ (y = privateName t r ∧ Span d e i)) := by
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨(pair_split a).1,.inl ⟨(pair_split a).2,b⟩⟩
  exact ⟨(pair_split a).1,.inr ⟨(pair_split a).2,b⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem primary_off (t d r e : Obj A) : OffReal (Primary t d r e) := by
  intro i x y p u
  rcases p.description with ⟨rfl,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact ⟨Outside.ne (.inl rfl) _,Outside.ne (.inl rfl) _⟩
  exact ⟨Outside.ne (.inl rfl) _,private_ne _ _ _⟩

omit [Nonempty N] [Nonempty R] in
theorem primary_low (t d r e : Obj A) : WRel (Primary t d r e) :=
  fun p q => main_low s (.const _ t) (.const _ d) (.const _ r) (.const _ e) p q

variable (c₀ : Facing (Primary t d r e) w w') (p₀' : Word (zero A) c w)
    (q₀' : Word (zero A) c w')
include c₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem primary_read (h : AtPos w' i x) (n : Outside x) :
    AtPos w i x := by
  obtain ⟨_,p,rfl|k⟩ := c₀.read h
  · exact p
  rcases k.description with ⟨rfl,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact p
  rcases n with l|l|l <;> exact (private_outer _ _ _ l).elim

include p₀' q₀'
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem primary_guards (h : Guards w') : Guards w := by
  have ad : ∀ {i x}, Address w i x ↔ Address w' i x :=
    c₀.address (primary_off _ _ _ _) p₀' q₀'
  constructor
  · intro i j x l u
    obtain ⟨_,v⟩ := h.1 _ _ _ (ad.mp l) u
    exact ⟨_,ad.mpr v⟩
  intro i m k a r' u
  obtain ⟨y,j,j',l⟩ := q₀'.find (p₀'.span u)
  rcases c₀ _ _ _ l.1 with v|v
  · obtain ⟨rfl,rfl,rfl⟩ := p₀'.single _ _ _ _ _ _ _ u ⟨v,l.2⟩
    exact h.2 _ _ _ _ _ l
  obtain ⟨_,k',n⟩ := v _ l.2
  exact (private_outer _ _ _ ((p₀'.unique ⟨_,_,u⟩ k').trans n.description.1)).elim

omit c₀ p₀' q₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem primary_pays (n : WordAt b d r e) (a₀ : Accepted (Endorsed J) t d r e) :
    Pays (Primary t d r e) (prior J e) (prior J d) d e := by
  intro w w' c j m v p q cmp h choice
  refine ⟨primary_guards cmp p q h,?_⟩
  have ad : ∀ {i x}, Address w i x ↔ Address w' i x :=
    cmp.address (primary_off _ _ _ _) p q
  rcases choice with ⟨_,⟨a,t',r',z,x,l,i,h',rfl⟩,y⟩|⟨l,o⟩
  · rcases cmp _ _ _ l.1 with j'|j'
    · exact .inl ⟨_,⟨_,_,_,_,_,⟨j',l.2⟩,i,h',rfl⟩,y⟩
    have aux (k) (u : Span m a k) : AtPos w k (formal A) ∧ t' = t ∧ r' = r ∧ Span d e k := by
      obtain ⟨_,v,z⟩ := j' _ u
      rcases z.description with ⟨rfl,⟨b,_⟩|⟨b,t⟩⟩
      · exact (private_outer _ _ _ b).elim
      exact ⟨v,(pair_split (pair_split b).2).1,(pair_split (pair_split b).2).2,t⟩
    have n₀ := q.limits l.1
    obtain ⟨_,rfl,rfl,_,le⟩ := aux a ⟨n₀.2.1,.inr rfl⟩
    have dm := lower_bound n.left (le.ord n.right) n₀.2.1 (fun k u => (aux k u).2.2.2.1)
    have mj := l.2.1
    have je := l.2.2.chain le n.right
    have cert := a₀ m z j ⟨dm,mj,je,i⟩ _ h' _ y
    exact .inr ⟨je,.inl (aux j l.2).1,h.2 _ _ _ _ _ l,mj,
      fun _ _ v => h.1.private_bound q l _ _ (ad.mp v),je.down n.right mj,cert⟩
  have u := l.chain (n.2.2.1.chain n.2.2.2.1 n.right) n.right
  refine .inr ⟨u,?_,o.2.1,o.2.2.1,fun _ _ v => o.2.2.2.1 _ _ (ad.mp v),
    u.down n.right o.2.2.1,o.2.2.2.2.2⟩
  exact o.1.imp (fun a => primary_read cmp a (.inl rfl))
    (fun a => primary_read cmp a (.inr (.inl rfl)))

#print axioms primary_pays

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
