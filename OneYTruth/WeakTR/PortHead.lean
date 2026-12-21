import OneYTruth.WeakTR.PortTop

/-! At the very first position the formal letter corresponds to o. Positive retained prefixes prevent a query at that position. -/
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


def HeadChange (b t d r i z : Obj A) :=
  Change b t d r b i z ∨ i = tag₁ A ∧ z = pair (head A) (formal A)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem head_off (b t d r : Obj A) : OffReal (HeadChange b t d r) := by
  rintro i x y (p|⟨_,q⟩) u
  · exact change_off _ _ _ _ _ _ _ _ p u
  obtain ⟨rfl,rfl⟩ := pair_split q
  exact ⟨Outside.ne (.inr (.inr rfl)) _,Outside.ne (.inl rfl) _⟩

theorem head_low (b t d r : Obj A) : WRel (HeadChange b t d r) := by
  intro X Γ i y p q
  exact (change_low s (.const _ b) (.const _ t) (.const _ d) (.const _ r)
    (.const _ b) p q).or (Defined.arithmetic s ((p.eq (.const _ (tag₁ A))).and
      (q.eq (.const _ (pair (head A) (formal A))))))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.headCompare (p : Sealed t d r b z) (q : Locked b w)
    (n : WordAt b d r b) (h : Word (zero A) b z) :
    Facing (HeadChange b t d r) w z := by
  intro a c y m
  refine .inr ?_
  intro i l
  have u : Part z i a c y := ⟨m,l⟩
  have v := h.span u
  rcases first_le (v.2.ord n.1) v.1 with k|k
  · obtain ⟨_,b,t⟩ := p.compare_root q _ _ k ⟨_,_,u⟩
    exact ⟨_,b,.inl t⟩
  subst i
  have i₀ : InPort (tag₁ A) d := ⟨v.1,first_le n.left n.2.1⟩
  obtain rfl := h.unique ⟨_,_,u⟩ ⟨_,_,p.front i₀⟩
  exact ⟨_,q.2.1,.inr ⟨rfl,rfl⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.withHead (p : Facing (Change b t d r b) w z) :
    Facing (HeadChange b t d r) w z := by
  intro a c y m
  rcases p _ _ _ m with l|l
  · exact .inl l
  refine .inr ?_
  intro i l'
  obtain ⟨_,k,u⟩ := l _ l'
  exact ⟨_,k,.inl u⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MakeA.compare (m : MakeA t b d r x y) (q : Saves b x) (n : WordAt b d r b) :
    AlignedState (HeadChange b t d r) x y := by
  obtain ⟨_,_,_,_,_,rfl,rfl,p,w⟩ := m
  obtain ⟨_,_,_,_,_,eq,frm,k,g,_⟩ := q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  have tgt := p.2.2.1
  refine ⟨_,_,_,_,_,rfl,rfl,frm,tgt,head_off _ _ _ _,frm.full,tgt.full,?_⟩
  intro i u v a₀ a₁
  rcases w _ _ _ a₀ a₁ with ⟨rfl,c⟩|⟨_,c,_,b₀,b₁⟩
  · obtain rfl := frm.full.single a₀ k
    obtain ⟨_,_,u⟩ := tgt.words.2 _ _ a₁
    have k' := c.ends u.finite
    exact ⟨_,g.1,k',c.headCompare g n k'⟩
  exact ⟨_,b₀,b₁,Facing.withHead (c.compare n.1)⟩

#print axioms MakeA.compare

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
