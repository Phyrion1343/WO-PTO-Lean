import OneYTruth.WeakTR.PortDivisionOwners

/-! Locality, peak identities, ticket recurrence and agreement after division. -/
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

section
omit div₀ s [Nonempty N] [Nonempty R] [Nonempty O]
include ts₀

theorem Carried.coord (p : Image h k y v) :
    Coord b tickets' v i w ↔ Coord b tickets y i w := by
  unfold Coord
  simp_rw [ts₀ p]

theorem Carried.fiber (p : Image h k y v) :
    Fiber b tickets' v i j ↔ Fiber b tickets y i j := by
  unfold Fiber
  simp_rw [ts₀.coord p]
end

include hs₀

include ts₀ in
omit [Nonempty R] in
theorem Division.position (p : Image h k y v) :
    Position b homes' tickets' v i j ↔ Position b homes tickets y i j := by
  unfold Position
  rw [hs₀.at_image s div₀.map p,ts₀.fiber p]

include rows rs₀ in
theorem Division.localRows : LocalRows b d' W₀ l₂ homes' reds' := by
  refine ⟨?_,?_,?_⟩
  · intro v h
    obtain ⟨_,_,p,r⟩ := (rs₀ _).mp h
    exact (hs₀ _).mpr ⟨_,_,p,rows.1 _ r⟩
  · intro v h
    obtain ⟨_,y,p,r⟩ := (hs₀ _).mp h
    obtain ⟨_,loc,lo,hi⟩ := rows.2.1 _ r
    have n := ((div₀.map.eq _ _ _).mp p).1
    have rp := div₀.rep s n
    refine ⟨(rp.ends p).2,div₀.localAt s p loc,
      fun _ g => rp.stop s div₀.src div₀.tgt p (lo _ g),?_⟩
    intro i t w
    obtain ⟨z,u,m,a⟩ := hi _ t ((rp.places div₀.src div₀.tgt p).mp w)
    obtain ⟨_,q⟩ := div₀.map.full n (rows.2.1 _ m).1
    exact ⟨_,rp.peak s div₀.src p q u,(hs₀ _).mpr ⟨_,_,q,m⟩,
      fun b => (rs₀ _).mpr ⟨_,_,q,a ((rs₀.at_image s div₀.map p).mp b)⟩⟩
  intro v w j a l n
  obtain ⟨_,_,k,_,p⟩ := div₀.map.all s (div₀.tgt.prior _ _ _ l).1
  have rp := div₀.rep s k
  obtain ⟨_,q,t⟩ := (rp.mirror p).mp l
  rw [hs₀.at_image s div₀.map p,hs₀.at_image s div₀.map t]
  exact rows.2.2 _ _ _ ((rp.ordinary div₀.src div₀.tgt p).mp a) q n

include ts₀ bill

theorem Division.booked : Booked op b W₀ homes' tickets' Θ₀ cap := by
  intro v i a t q
  obtain ⟨_,_,p,r⟩ := (hs₀ _).mp a
  have rp := div₀.rep s ((div₀.map.eq _ _ _).mp p).1
  obtain ⟨_,_,l,m,u,⟨_,_,k,f,e⟩,z⟩ := bill.1 _ _ r t ((rp.places div₀.src div₀.tgt p).mp q)
  exact ⟨_,_,(ts₀ p).mpr l,m,u,⟨_,_,k,(ts₀.coord p).mpr f,e⟩,
    fun _ _ t => z _ _ ((ts₀ p).mp t)⟩

theorem Division.agrees : Agrees b W₀ homes' tickets' := by
  intro v w j i m u a l t e q z
  obtain ⟨_,_,p,r⟩ := (hs₀ _).mp a
  have rp := div₀.rep s ((div₀.map.eq _ _ _).mp p).1
  obtain ⟨_,l',p'⟩ := (rp.mirror p).mp l
  exact (ts₀ p').mpr (bill.2.2 _ _ _ _ _ _ r l' t e
    ((rp.places div₀.src div₀.tgt p').mp q) ((ts₀ p).mp z))

#print axioms Division.localRows
#print axioms Division.booked
#print axioms Division.agrees

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
