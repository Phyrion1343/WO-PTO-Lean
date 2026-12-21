import OneYTruth.WeakTR.PortPacketCopy

/-! No new edge enters a sleeping group from beyond its end. -/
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

variable {r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : Obj A}
variable (sm : AddressMap x u a b g e h)
include sm
variable (cpy : SameCopy p₀ l₀ x u g h e p₁ l₁)
include cpy

variable (src : Frame d p₀ f l₀) (nap : Sleeping d p₀ l₀ r k₀ z)
include src nap

omit [Nonempty R] in
theorem maintain (cut : ¬Span r z x) (end₀ : mem z u)
    (limit : Le u d) (owner : Image g k r v) (top₀ : Image g k z w)
    (seat : ∀ j, lookup p₀ u j → ¬Span r z j) : Sleeping e p₁ l₁ v k₀ w := by
  have c₀ := intact_copy s sm cpy src.data.single cut end₀ owner
  have oz := member_ord src.tree.ord nap.1
  have oe := sm.pos.ordinal sm.order
  have m : mem w e := (sm.pos.onto _).mpr ⟨_,top₀⟩
  have uniq : Single (Image g k) := fun _ _ _ q t => sm.pos.domain.single q t
  refine ⟨m,c₀.nap oz nap.2.1 (.inr rfl) owner top₀ uniq,?_⟩
  intro i j n l p h
  obtain ⟨b,y,q⟩ := c₀.interval oz nap.2.1 (.inr rfl) owner top₀ uniq
    (member_ord oe ((sm.pos.onto _).mpr ⟨_,owner⟩)) h
  rcases parent_source s sm cpy p with ⟨k',a,_,t,edge,r'⟩|⟨_,_,edge,t⟩
  · obtain rfl := sm.origin_eq s (sm.origin s q) r'
    have na := limit.down src.tree.ord (sm.coordinates t).2.1
    have le : Le a z := by
      rcases SetTree.Build.compare _ _ (member_ord src.tree.ord na) oz with h|h|h
      · exact .inl h
      · exact .inr h
      exact (nap.2.2 _ _ na h edge y).elim
    exact opposite (member_ord oe m)
      (copy_inside s sm cut y top₀ q r' (src.tree.back na edge) le t) l
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order q t)
  exact seat _ edge y

omit [Nonempty R] in
theorem maintain_positive (cut : ¬Span r z x) (end₀ : mem z u)
    (lim : mem u d) (owner : Image g k r v) :
    ∃ w, Image g k z w ∧ Sleeping e p₁ l₁ v k₀ w := by
  obtain ⟨_,t⟩ := later_tile s sm owner (nap.2.1.start (member_ord sm.ord end₀)) end₀
  exact ⟨_,t,maintain s sm cpy src nap cut end₀ (.inl lim) owner t
    (fun j p => nap.2.2 _ _ lim end₀ p)⟩

omit [Nonempty R] in
theorem maintain_split (cut : ¬Span r z x) (eq : u = d) (owner : Image g k r v) :
    ∃ w, Image g k z w ∧ Sleeping e p₁ l₁ v k₀ w := by
  subst u
  obtain ⟨_,t⟩ := later_tile s sm owner (nap.2.1.start (member_ord sm.ord nap.1)) nap.1
  refine ⟨_,t,maintain s sm cpy src nap cut nap.1 (.inr rfl) owner t ?_⟩
  exact fun _ p => (SetTree.irrefl _ ((Exact.get src.edges).mp p).1).elim

#print axioms maintain_positive
#print axioms maintain_split

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
