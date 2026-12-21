import OneYTruth.WeakTR.PortTicketUnit

/-! The actual old ticket at row c yields a common list of seams realizing (14) and (15), including at blue observers. -/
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


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

include src rows bill

theorem TicketRows.red_seam_list (lab : MarkedBy d l₀ top)
    (fire : Firing d p₀ f l₀ u x c) (nap : Rest d p₀ f l₀ x k₀ z) (after : mem z u)
    (red : mem x reds) (sz : SizeAt f x a') (pos : mem (zero A) a')
    (l : Coord b tickets x a' r) (size : mem d' (omega A))
    (full : ∀ j, InPort j bound → Link f' j u' x') :
    ∃ m F h, RedPrice cost p₀ l₀ u m ∧ mem m Θ₀ ∧ Series op m r F ∧
      (∀ n, mem (F n) cap) ∧ Times F d' h ∧ ListAt f' u' x' bound d' h ∧
      ∀ y t w, mem y d → Interior f l₀ c x y → Tick tickets y c t w →
        mem m t ∧ op t (pair r w) ∧ ∀ i v, Time F i v → mem v w ∧ op t (pair v w) := by
  have rx := rows.1 _ red
  have place := SizeAt.place sz ⟨pos,.inr rfl⟩
  have coord := bill.1.boundary rs.coords rx place l
  have p := bill.1.strict s src rs.coords rs.tickets rx place
    (.inl ⟨(at_zero rs.coords.base).symm,rfl⟩) l pos
  obtain ⟨m,F,h,t,small,ser,v,tt,w,absorb⟩ :=
    rs.absorbed s src lab fire nap after p coord size full
  refine ⟨_,_,_,t,small,ser,v,tt,w,?_⟩
  intro y g o n cone tick
  have ht := fire.2.2.1
  have hy := (rows.at_heat s src n cone.1 ht).mpr rx
  have hi := (rows.2.1 _ rx).2.1.tall src.words ht
  obtain ⟨_,e,_⟩ := cone.at_base s src n
  have charge := (bill.2.1 _ _ _ _ _ hy hi (link_place e) tick ⟨cone.1.2,ht⟩).2 _ red nap
  obtain ⟨k,_,⟨_,_,j,bdy,check⟩,_⟩ := bill.1.entry hy hi (link_place e) tick
  obtain ⟨oc,_,sz',q⟩ := ht
  obtain rfl := sz.unique src.words sz'
  obtain rfl := before_eq j q
  have eq := bill.1.single rx place rs.coords.base
    (bill.align s src rows hy cone.1.2 oc (.inl j.1) place bdy) l
  subst r
  obtain ⟨drop,fit⟩ := absorb y g o n cone k charge check
  exact ⟨drop,check,fit⟩

#print axioms TicketRows.red_seam_list

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
