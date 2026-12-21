import OneYTruth.WeakTR.PortBlockCopy

/-! Exact images of all dormant intervals, including intervals to the left of the root. -/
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


variable (cp : BlockCopy d p₀ f l₀ u x c a' g h d' p₂ W₀ l₂)
include cp

variable (rs₀ : RepSet h reds reds') (st : Staff k₀ d p₀ f l₀ reds)
    (vis : ¬Dormant k₀ d p₀ f l₀ reds u)

omit [Nonempty R] in
theorem BlockCopy.pull_rest (p : Image h k y v) (nap : Rest d p₀ f l₀ y k₀ z)
    (n₀ : mem z u) (new : Rest d' p₂ W₀ l₂ v k₀ w) : Image h k z w := by
  obtain ⟨_,a,t⟩ := cp.end_copy s p nap n₀
  obtain rfl := t.1.2.1.end_unique new.1.2.1 (member_ord cp.tgt.tree.ord t.1.1)
    (member_ord cp.tgt.tree.ord new.1.1)
  exact a

omit [Nonempty R] in
theorem BlockCopy.old_span (p : Image g k y v) (nap : Rest d p₀ f l₀ y k₀ z)
    (n₀ : mem z u) (new : Rest d' p₂ W₀ l₂ v k₀ w) (a : Span v w i) :
    ∃ j, Span y z j ∧ Image g k j i := by
  obtain ⟨_,q,b⟩ := cp.rest s p nap n₀
  obtain rfl := b.1.2.1.end_unique new.1.2.1 (member_ord cp.tgt.tree.ord b.1.1)
    (member_ord cp.tgt.tree.ord new.1.1)
  have it := intact_copy s cp.map (.inr ⟨cp.ed,cp.lab⟩)
    cp.src.data.single (nap.1.cut cp.src cp.root) n₀ p
  exact it.interval (member_ord cp.src.tree.ord nap.1.1) nap.1.2.1 (.inr rfl) p q
    (fun _ _ _ l r => cp.map.pos.domain.single l r)
    (member_ord cp.tgt.tree.ord (cp.map.bound s (cp.map.origin s p))) a

include vis

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BlockCopy.below (p : Image h k y v) (r : mem y reds)
    (nap : Rest d p₀ f l₀ y k₀ z) : mem z u :=
  nap.1.after cp.src cp.tip.1.1 (fun q => vis ⟨_,_,r,nap,q⟩) ((cp.map.eq _ _ _).mp p).2.1

include rs₀ st

omit [Nonempty R] in
theorem BlockCopy.asleep (p : Image h k y v) :
    Dormant k₀ d' p₂ W₀ l₂ reds' v ↔ Dormant k₀ d p₀ f l₀ reds y := by
  constructor
  · rintro ⟨u,w,r,new,a⟩
    obtain ⟨_,x₀,q,b⟩ := (rs₀ _).mp r
    obtain ⟨_,nap,_⟩ := st _ b
    obtain ⟨_,t,_⟩ := cp.map.canonical s q
    obtain ⟨_,j,l⟩ := cp.old_span s t nap (cp.below vis q b nap) new a
    obtain rfl := cp.map.origin_eq s p (cp.map.origin s l)
    exact ⟨_,_,b,nap,j⟩
  rintro ⟨z₀,z,b,nap,j,u⟩
  obtain ⟨_,q⟩ := cp.map.full ((cp.map.eq _ _ _).mp p).1
    (cp.map.ord.1 _ ((cp.map.eq _ _ _).mp p).2.1 _ j)
  obtain ⟨_,l,new⟩ := cp.end_copy s q nap (cp.below vis q b nap)
  refine ⟨_,_,(rs₀ _).mpr ⟨_,_,q,b⟩,new,cp.map.increasing s q p j,?_⟩
  rcases u with n|rfl
  · exact .inl (cp.map.increasing s p l n)
  exact .inr (cp.map.single _ p l)

#print axioms BlockCopy.asleep

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
