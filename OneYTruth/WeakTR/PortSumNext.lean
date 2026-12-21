import OneYTruth.WeakTR.PortSumUnique

/-! The first hot word ends at the height of the preceding owner. -/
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

theorem Plus.unique (o : IsOrd k) (p : Plus c k v) (q : Plus c k w) : v = w := by
  obtain ⟨_,t⟩ := p
  obtain ⟨_,t'⟩ := q
  have h := scale_iff.mp t
  have l := scale_iff.mp t'
  rcases SetTree.Build.compare _ _ h.ord l.ord with m|m|m
  · obtain ⟨_,a⟩ := l.onto _ h.start m
    obtain ⟨_,b⟩ := h.total _ (l.bound a).1
    exact (SetTree.irrefl _ (agree_scales s h l o o b a ▸ (h.bound b).2.2)).elim
  · exact m
  obtain ⟨_,a⟩ := h.onto _ l.start m
  obtain ⟨_,b⟩ := l.total _ (h.bound a).1
  exact (SetTree.irrefl _ (agree_scales s l h o o b a ▸ (l.bound b).2.2)).elim

theorem Plus.next (p : Plus c j v) (q : Plus c k w)
    (l : Register.Later j k) (o : IsOrd k) : Register.Later v w := by
  obtain ⟨_,t⟩ := p
  obtain ⟨_,t'⟩ := q
  exact scale_next s (scale_iff.mp t) (scale_iff.mp t') l o

def HotSeam (c h x k z : Obj A) :=
  ∃ j y v, Register.Later j k ∧ Image h j x y ∧ Plus c j v ∧
    ∀ r, mem r z ↔ r = triple (zero A) v (Addr y)

theorem hot_seam (o : IsOrd c) (v : mem (zero A) c) (r₀ : AddressMap x u a b g e h)
    (m : Le k a) (n : mem (zero A) k) : ∃ z, HotSeam c h x k z := by
  obtain ⟨j,p⟩ := precedes (m.up (omega_ord _) r₀.copies) n
  obtain ⟨y,q⟩ := r₀.full (.inl (m.down r₀.count p.1)) r₀.first
  obtain ⟨_,t⟩ := plus s o (member_ord (m.ord r₀.count) p.1)
  obtain ⟨_,_,_,c⟩ := constant t.ord (t.le.down t.ord v) (Addr y)
  exact ⟨_,_,_,_,p,q,t,c⟩

theorem HotSeam.unique (r₀ : AddressMap x u a b g e h)
    (m : Le k a) (p : HotSeam c h x k z) (q : HotSeam c h x k z') : z = z' := by
  obtain ⟨_,_,_,n,r,l,u⟩ := p
  obtain ⟨_,_,_,n',r',l',u'⟩ := q
  obtain rfl := before_eq n n'
  obtain rfl := r₀.single _ r r'
  obtain rfl := l.unique s (member_ord (m.ord r₀.count) n.1) l'
  exact SetTree.ext (fun i => (u i).trans (u' i).symm)

#print axioms Plus.next
#print axioms HotSeam.unique
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
