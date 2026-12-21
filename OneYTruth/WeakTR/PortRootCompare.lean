import OneYTruth.WeakTR.PortSealRoot

/-! §3.1. The locked first symbol and the formal first symbol are treated separately. After any non-first seam all surviving positions compare by the ordinary relation. -/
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

def Locked (b f : Obj A) :=
  Word (zero A) b f ∧ AtPos f (tag₁ A) (head A) ∧
  ∀ i, Span (tag₁ A) b i → AtPos f i (star A)

def CompareAfter (L : Class₂ A) (f g m : Obj A) :=
  ∀ i y, mem m i → AtPos g i y → ∃ x, AtPos f i x ∧ L i (pair x y)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.compare_root (p : Sealed t d r b g) (q : Locked b f) :
    CompareAfter (Change b t d r b) f g (tag₁ A) := by
  obtain ⟨_,_,a,w,k⟩ := p
  rintro i y l ⟨m,n,h⟩
  rcases k.part.mp h with u|u
  · obtain ⟨rfl,rfl,rfl⟩ := a.segment u.1
    have m' := u.2.2.chain w.1.order w.1.finish
    exact ⟨_,q.2.2 i ⟨l,m'⟩,change_iff.mpr (.inl ⟨rfl,rfl,u.2.2⟩)⟩
  obtain ⟨rfl,rfl,rfl⟩ := w.segment u.1
  exact ⟨_,q.2.2 i ⟨l,u.2.2⟩,change_iff.mpr (.inr (.inl ⟨.inr rfl,rfl,u.2⟩))⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CompareAfter.cut (q : CompareAfter L f g i) (l : Le i m)
    (u : Word (zero A) e f) (w : Word (zero A) e g)
    (p : Restrict f m e f') (r : Restrict g m e g') : Facing L f' g' := by
  intro a b y t
  obtain ⟨_,_,z,h⟩ := r.spec.mp t
  refine .inr ?_
  intro j n
  have v := h.new w.finish n
  obtain ⟨x,k,d⟩ := q _ _ (l.up (v.2.ord w.finish) v.1)
    ⟨_,_,z,h.old ((w.limits z).2.2.ord w.finish) n⟩
  exact ⟨_,(p.at_pos u u.finish).mpr ⟨v,k⟩,d⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CompareAfter.splice (q : CompareAfter L f g i) (l : Le i m)
    (u : Word (zero A) e f) (w : Word (zero A) e g)
    (v : Word (zero A) a h) (z : Word (zero A) a h')
    (c : Facing L h h') (n : Le m a)
    (p : Splice h f m e f') (r : Splice h' g m e g') : Facing L f' g' := by
  obtain ⟨_,_,a₀,b₀,c₀⟩ := p
  obtain ⟨_,_,a₁,b₁,c₁⟩ := r
  exact (c.cut v z a₀ a₁ (n.ord v.finish)).join (q.cut l u w b₀ b₁) c₀ c₁

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Sealed.after_seam (p : Sealed t d r b g) (q : Locked b f)
    (u : Word (zero A) b g) (l : Le (tag₁ A) m)
    (v : Word (zero A) a h) (z : Word (zero A) a h')
    (c : Facing (Change b t d r b) h h') (n : Le m a)
    (a₀ : Splice h f m b f') (a₁ : Splice h' g m b g') :
    Facing (Change b t d r b) f' g' :=
  (p.compare_root q).splice l q.1 u v z c n a₀ a₁

#print axioms Sealed.after_seam
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
