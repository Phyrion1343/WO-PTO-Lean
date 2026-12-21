import OneYTruth.WeakTR.PortDivision

/-! Both directions of the sleeping interval test for any copy number, including columns before the cut. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (div₀ : Division d p₀ f l₀ x m c a' g h d' p₂ W₀ l₂)
include div₀

variable (rs₀ : RepSet h reds reds') (st : Staff k₀ d p₀ f l₀ reds)

omit [Nonempty R] in
theorem Division.end_copy (p : Image h k y v) (nap : Rest d p₀ f l₀ y k₀ z) :
    ∃ w, Image h k z w ∧ Rest d' p₂ W₀ l₂ v k₀ w := by
  obtain ⟨_,a,r⟩ := div₀.map.canonical s p
  obtain ⟨w,t,u⟩ := div₀.rest s a nap
  refine ⟨_,?_,u⟩
  rcases r with rfl|n
  · exact div₀.map.origin s t
  have h := nap.1.after div₀.src div₀.map.first (nap.1.split div₀.src div₀.ex) n
  have q := div₀.map.fixed ((div₀.map.eq _ _ _).mp p).1 h
  exact (div₀.map.single _ (div₀.map.fixed (div₀.map.coordinates t).1 h)
    (div₀.map.origin s t)) ▸ q

omit [Nonempty R] in
theorem Division.pull_rest (p : Image h k y v) (nap : Rest d p₀ f l₀ y k₀ z)
    (new : Rest d' p₂ W₀ l₂ v k₀ w) : Image h k z w := by
  obtain ⟨_,a,t⟩ := div₀.end_copy s p nap
  obtain rfl := t.1.2.1.end_unique new.1.2.1 (member_ord div₀.tgt.tree.ord t.1.1)
    (member_ord div₀.tgt.tree.ord new.1.1)
  exact a

omit [Nonempty R] in
theorem Division.old_span (p : Image g k y v) (nap : Rest d p₀ f l₀ y k₀ z)
    (new : Rest d' p₂ W₀ l₂ v k₀ w) (a : Span v w i) :
    ∃ j, Span y z j ∧ Image g k j i := by
  obtain ⟨_,q,b⟩ := div₀.rest s p nap
  obtain rfl := b.1.2.1.end_unique new.1.2.1 (member_ord div₀.tgt.tree.ord b.1.1)
    (member_ord div₀.tgt.tree.ord new.1.1)
  have it := intact_copy s div₀.map (.inl ⟨_,div₀.ed,div₀.lab⟩)
    div₀.src.data.single (nap.1.split div₀.src div₀.ex) nap.1.1 p
  exact it.interval (member_ord div₀.src.tree.ord nap.1.1) nap.1.2.1 (.inr rfl) p q
    (fun _ _ _ l r => div₀.map.pos.domain.single l r)
    (member_ord div₀.tgt.tree.ord (div₀.map.bound s (div₀.map.origin s p))) a

include rs₀ st

omit [Nonempty R] in
theorem Division.asleep (p : Image h k y v) :
    Dormant k₀ d' p₂ W₀ l₂ reds' v ↔ Dormant k₀ d p₀ f l₀ reds y := by
  constructor
  · rintro ⟨u,w,r,new,a⟩
    obtain ⟨_,x₀,q,b⟩ := (rs₀ _).mp r
    obtain ⟨_,nap,_⟩ := st _ b
    obtain ⟨_,t,_⟩ := div₀.map.canonical s q
    obtain ⟨_,j,l⟩ := div₀.old_span s t nap new a
    obtain rfl := div₀.map.origin_eq s p (div₀.map.origin s l)
    exact ⟨_,_,b,nap,j⟩
  rintro ⟨z₀,z,b,nap,j,u⟩
  obtain ⟨_,q⟩ := div₀.map.full ((div₀.map.eq _ _ _).mp p).1
    (div₀.src.tree.ord.1 _ ((div₀.map.eq _ _ _).mp p).2.1 _ j)
  obtain ⟨_,l,new⟩ := div₀.end_copy s q nap
  refine ⟨_,_,(rs₀ _).mpr ⟨_,_,q,b⟩,new,div₀.map.increasing s q p j,?_⟩
  rcases u with n|rfl
  · exact .inl (div₀.map.increasing s p l n)
  exact .inr (div₀.map.single _ p l)

#print axioms Division.asleep

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
