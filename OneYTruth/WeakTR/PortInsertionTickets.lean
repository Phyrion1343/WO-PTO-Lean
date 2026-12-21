import OneYTruth.WeakTR.PortInsertionRows

/-! Every F charged to an old point is old, and its direct G sum is unchanged. -/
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

variable {l₄ : Obj A}

variable (ins : Insertion d p₀ f l₀ u h m r p₄ W₂ l₄ g d' p₂ W₀ l₂)
include ins

variable (call₀ : Ordinary l₀ u) (st : Staff k₀ d p₀ f l₀ reds)
    (cutr : Within reds u reds')
include call₀

variable (rows : LocalRows b d f l₀ homes reds) (cuth : Within homes u homes')
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (tgt : Frame d' p₂ W₀ l₂)
include tgt

include cuth cutr st bill

theorem Insertion.tickets_kept :
    TicketRows op cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets Θ₀ cap := by
  have cut := ins.kept s tgt
  refine ⟨?_,?_,?_⟩
  · intro y j h l p
    obtain ⟨q,n⟩ := (cuth _).mp h
    exact bill.1 _ _ q l ((cut.place n).mp p)
  · intro y j a v x h l p t q
    obtain ⟨r,n⟩ := (cuth _).mp h
    have nx := q.1.inside n (cut.small₁ j)
    obtain ⟨k,price⟩ := bill.2.1 _ _ _ _ _ r l ((cut.place n).mp p) t ((cut.peak s n).mp q)
    refine ⟨fun ne => k (fun u => ne ((cutr _).mpr ⟨u,nx⟩)),?_⟩
    intro z rx nap i w due fee
    have red := ((cutr _).mp rx).1
    have old := ins.recover call₀ st cutr rx nap
    obtain ⟨_,b₀,c,k₀,q₀⟩ := due
    have ni := ins.off_old s nx c (.inl (.inl k₀))
    have before : SameBefore u p₂ p₀ := fun _ _ l => cut.same.parent l
    refine price _ red old _ _ ⟨ins.old ni,b₀,(cut.same.parent ni).mp c,
      (cut.kind ni).mp k₀,q₀.imp id ?_⟩ ?_
    · exact fun a => ⟨before.trace s tgt.tree cut.new n a.1,a.2⟩
    unfold Fee
    rw [ins.fee s call₀ ni]
    exact fee
  intro y x j i a v h e z l q t
  obtain ⟨r,n⟩ := (cuth _).mp h
  exact bill.2.2 _ _ _ _ _ _ r ((cut.link n).mp e) z l
    ((cut.place (cut.small₁ _ _ _ n e)).mp q) t

#print axioms Insertion.tickets_kept

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
