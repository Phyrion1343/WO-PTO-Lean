import OneYTruth.WeakTR.PortGraft

/-! Total tables for substitution into every column of the answer. -/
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

variable (frm : Frame d p₀ f l₀) (last₀ : mem u d)
    (tm₀ : Template a d' p₁ f' l₁) (add₀ : SumScale u d' g e)
include frm last₀ tm₀ add₀

omit [Nonempty R] [Nonempty N] in
theorem carry_map : MapOn (CarryData l₀ l₁ u g) e := by
  have a := offset_suffix s add₀
  intro v n
  rcases a.cover _ n with p|⟨i,h⟩
  · obtain ⟨_,q,t⟩ := frm.data.2 _ (frm.tree.ord.1 _ last₀ _ p)
    refine ⟨_,.inl ⟨p,q⟩,?_⟩
    rintro _ (⟨_,r⟩|⟨_,r,_⟩)
    · exact t _ r
    exact (a.lower r p).elim
  have h₀ := tm₀.2.2.1
  obtain ⟨_,q,t⟩ := h₀.data.2 _ (a.into h).1
  refine ⟨_,.inr ⟨_,h,q⟩,?_⟩
  rintro _ (⟨l,_⟩|⟨_,l,y⟩)
  · exact (a.lower h l).elim
  obtain rfl := a.injective h₀.tree.ord h l
  exact t _ y

omit frm last₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem graft_defined (p : lookup f' i w) : OnLetters (Offset g) w := by
  have v := tm₀.2.2.1
  obtain ⟨_,_,q⟩ := v.words.2 _ _ p
  intro a b y h
  exact add₀.total _ (v.inside b _ _ (v.full.domain p)
    ⟨_,p,_,_,h,(q.limits h).2.1,.inr rfl⟩)

theorem carry_words (v₀ : Word (zero A) b h) (k : Le a b) :
    MapOn (CarryWord f f' u g a h) e := by
  have x := offset_suffix s add₀
  intro v n
  rcases x.cover _ n with p|⟨i,l⟩
  · obtain ⟨_,q,t⟩ := frm.full.2 _ (frm.tree.ord.1 _ last₀ _ p)
    refine ⟨_,.inl ⟨p,q⟩,?_⟩
    rintro _ (⟨_,r⟩|⟨_,_,r,_⟩)
    · exact t _ r
    exact (x.lower r p).elim
  have h₀ := tm₀.2.2.1
  obtain ⟨_,p⟩ := h₀.word (x.into l).1
  obtain ⟨_,_,w⟩ := h₀.words.2 _ _ p
  obtain ⟨_,_,z⟩ := bind_word s (offset_low s g) x.single
    (tm₀.2.2.2 _ _ p).1 w (graft_defined tm₀ add₀ p) v₀ k
  refine ⟨_,.inr ⟨_,_,l,p,z⟩,?_⟩
  rintro _ (⟨q,_⟩|⟨_,_,q,m,b⟩)
  · exact (x.lower l q).elim
  obtain rfl := x.injective h₀.tree.ord l q
  obtain rfl := h₀.full.single p m
  exact b.unique s w z

#print axioms carry_words
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
