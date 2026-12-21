import OneYTruth.WeakTR.PortPruneRows

/-! Ticket values are carried verbatim. The old red lower bounds cover every surviving obligation. -/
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


variable (cut : Prune d p₀ f l₀ u m p₂ W₀ l₂) (cuth : Within homes u homes')
    (cutr : Within reds u reds')

variable (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (st : Staff k₀ d p₀ f l₀ reds) (vis : ¬Dormant k₀ d p₀ f l₀ reds u)
include cut

variable (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy u l₂ T) (bk : Bank cost T (zero A) Θ₀)
include cuth cutr rows bill st vis mrk mrk' bk

theorem Prune.ticketRows : TicketRows op cost k₀ b u p₂ W₀ l₂ homes' reds' tickets Θ₀ cap := by
  refine ⟨?_,?_,?_⟩
  · intro y j h l p
    obtain ⟨q,n⟩ := (cuth _).mp h
    exact bill.1 _ _ q l ((cut.place n).mp p)
  · intro y j a v x h l p t q
    obtain ⟨r,n⟩ := (cuth _).mp h
    have nx := q.1.inside n (cut.tgt.inside j)
    obtain ⟨k,price⟩ := bill.2.1 _ _ _ _ _ r l ((cut.place n).mp p) t ((cut.peak s n).mp q)
    refine ⟨fun ne => k (fun u => ne ((cutr _).mpr ⟨u,nx⟩)),?_⟩
    intro z rx nap i w due fee
    have red := ((cutr _).mp rx).1
    have old := cut.rest cutr st vis rx nap
    obtain ⟨ni,b₀,c,k₀,q₀⟩ := due
    have pr := (cut.par.get.mp c).2
    have kind := (cut.lab.kind ni).mpr k₀
    obtain ⟨w₀,fee₀⟩ := fee_exists s cut.src mrk bk (.inr rfl) i
    have own := (rows.2.1 _ (rows.1 _ red)).2.1.1
    have lt := fee_bound s cut.src cut.tgt cut.rewrite st red old ni b₀ pr kind mrk mrk' bk
      own fee₀ fee
    have k : Due d p₀ l₀ x z y i := by
      refine ⟨cut.old ni,b₀,pr,kind,q₀.imp id ?_⟩
      exact fun a => ⟨a.1.mono (fun _ _ p => (cut.par.get.mp p).2),a.2⟩
    exact lt.chain (price _ red old _ _ k fee₀)
      (member_ord bk.cap (bill.1.entry r l ((cut.place n).mp p) t).1)
  intro y x j i a v h e z l q t
  obtain ⟨r,n⟩ := (cuth _).mp h
  exact bill.2.2 _ _ _ _ _ _ r ((cut.link n).mp e) z l
    ((cut.place (cut.tgt.inside _ _ _ n e)).mp q) t

#print axioms Prune.ticketRows

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
