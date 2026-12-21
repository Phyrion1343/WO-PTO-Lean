import OneYTruth.WeakTR.PortDivisionDue

/-! Section 5.2. A split inside an old f can reduce its fee. A copied f has exactly the old fee in each copy. -/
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

variable (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)

variable (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) (bk : Bank cost T (zero A) Θ₀)
include st mrk mrk' bk

theorem Division.fee_le (p : Image h k i w) (red : mem r reds) (nap : Rest d p₀ f l₀ r k₀ z)
    (after : mem z i) (par : lookup p₀ i r) (chip : Kind l₀ i (chipF A))
    (own : Kind l₀ r (normal A)) (price : Fee cost d p₀ l₀ i v) (next : Fee cost d' p₂ l₂ w u) :
    Le u v := by
  rcases ((div₀.map.eq _ _ _).mp p).2.2 with ⟨n,rfl⟩|⟨l,_⟩
  · exact fee_bound s div₀.src div₀.tgt div₀.rewrite st red nap n after par chip
      mrk mrk' bk own price next
  exact .inr (fee_divide s div₀.src mrk div₀.tgt mrk' bk div₀.map div₀.ed div₀.lab
    p l price next).symm

theorem Division.pays (p : Image h k y v) (a₀ : Image h k r u)
    (red : mem r reds) (nap : Rest d p₀ f l₀ r k₀ z)
    (new : Rest d' p₂ W₀ l₂ u k₀ z') (ord : Ordinary l₀ y) (own : Kind l₀ r (normal A))
    (pay : PaysFor cost d p₀ l₀ r z y m₀) (om : IsOrd m₀) :
    PaysFor cost d' p₂ l₂ u z' v m₀ := by
  rintro w a ⟨n,h₀,par,chip,earlier⟩ next
  obtain ⟨k',i,t,ni,q⟩ := div₀.map.all s n
  obtain ⟨_,par₀,a₁⟩ := (div₀.mirror_parent s q).mp par
  obtain rfl := div₀.map.origin_eq s a₁ a₀
  have l := (image_strict s div₀.map (div₀.pull_rest s a₁ nap new) q).mpr h₀
  have b := ((div₀.rep s t).kinds div₀.src div₀.tgt q).mp chip
  have rel := div₀.due_order s p q a₀ a₁ par₀ ord b earlier
  obtain ⟨_,pr⟩ := fee_exists s div₀.src mrk bk (.inr rfl) i
  exact (div₀.fee_le s st mrk mrk' bk q red nap l par₀ b own pr next).chain
    (pay _ _ ⟨ni,l,par₀,b,rel⟩ pr) om

include rs₀ hs₀ ts₀ rows bill

theorem Division.ticketRows :
    TicketRows op cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets' Θ₀ cap := by
  refine ⟨div₀.booked s hs₀ ts₀ bill,?_,div₀.agrees s hs₀ ts₀ bill⟩
  intro v i m₀ w u hv hi pos tick peak
  obtain ⟨k,y,p,hy⟩ := (hs₀ _).mp hv
  have n := ((div₀.map.eq _ _ _).mp p).1
  have rp := div₀.rep s n
  have q := (rp.places div₀.src div₀.tgt p).mp pos
  have t := (ts₀ p).mp tick
  obtain ⟨r,path,home,_⟩ := (rows.2.1 _ hy).2.2.2 i hi q
  obtain ⟨_,a⟩ := div₀.map.full n (rows.2.1 _ home).1
  obtain rfl := (rp.peak s div₀.src p a path).unique s div₀.tgt (rp.ends p).2 peak
  obtain ⟨blue,red⟩ := bill.2.1 _ _ _ _ _ hy hi q t path
  refine ⟨fun h => blue (fun m => h ((rs₀ _).mpr ⟨_,_,a,m⟩)),?_⟩
  intro z' r' new
  have l := (rs₀.at_image s div₀.map a).mp r'
  obtain ⟨_,nap,_⟩ := st _ l
  exact div₀.pays s st mrk mrk' bk p a l nap new (.inl (rows.2.1 _ hy).2.1.1)
    (rows.2.1 _ home).2.1.1 (red _ l nap) (member_ord bk.cap (bill.1.entry hy hi q t).1)

#print axioms Division.ticketRows

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
