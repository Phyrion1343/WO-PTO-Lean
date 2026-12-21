import OneYTruth.WeakTR.PortOrdinaryOrigins

/-! A local column, all its high endpoints and its entire ticket table survive an ordinary step. -/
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

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay

variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem OrdinaryCopy.earlier (p : Image h k y v) (tr : Trace (Link f i) y z) : mem z u :=
  tr.inside ((pay.map.eq _ _ _).mp p).2.1
    (fun _ _ a b => pay.map.ord.1 _ a _ (pay.src.prior _ _ _ b).2)

omit [Nonempty R] in
theorem OrdinaryCopy.ord_copy (p : Image h k y v) : Ordinary l₂ v ↔ Ordinary l₀ y :=
  or_congr (kind_image s pay.map pay.lab p) (kind_image s pay.map pay.lab p)

include hs₀
include rows rs₀ in
theorem OrdinaryCopy.localRows : LocalRows b d' W₀ l₂ homes' reds' := by
  refine ⟨?_,?_,?_⟩
  · intro v h
    obtain ⟨_,_,p,r⟩ := (rs₀ _).mp h
    exact (hs₀ _).mpr ⟨_,_,p,rows.1 _ r⟩
  · intro v h
    obtain ⟨_,y,p,r⟩ := (hs₀ _).mp h
    obtain ⟨_,loc,lo,hi⟩ := rows.2.1 _ r
    have n := ((pay.map.eq _ _ _).mp p).1
    obtain ⟨_,q,_⟩ := pay.map.canonical s p
    refine ⟨pay.map.bound s p,pay.localAt s q loc,
      fun _ g => pay.stop s p (lo _ g),?_⟩
    intro i t w
    obtain ⟨z,u,m,a⟩ := hi _ t ((pay.places s p).mp w)
    obtain ⟨_,q⟩ := pay.map.full n (pay.earlier p u.1)
    exact ⟨_,pay.peak s p q ((pay.places s p).mp w) u,(hs₀ _).mpr ⟨_,_,q,m⟩,
      fun b => (rs₀ _).mpr ⟨_,_,q,a ((rs₀.at_image s pay.map p).mp b)⟩⟩
  intro v w j a l n
  obtain ⟨_,_,k,_,p⟩ := pay.map.all s (pay.tgt.prior _ _ _ l).1
  have e := (pay.ord_copy s p).mp a
  rw [hs₀.at_image s pay.map p]
  rcases pay.origins s p l with ⟨_,q,t⟩|⟨_,_,t,path⟩
  · rw [hs₀.at_image s pay.map t]
    exact rows.2.2 _ _ _ e q n
  rw [hs₀.at_image s pay.map t]
  have m := pay.old ((pay.map.eq _ _ _).mp t).2.1
  have z := (pay.ord_copy s t).mp (pay.tgt.targets.target l)
  exact (rows.stays s pay.src m z n path).symm

include ts₀ bill

theorem OrdinaryCopy.booked : Booked op b W₀ homes' tickets' Θ₀ cap := by
  intro v i a t q
  obtain ⟨_,_,p,r⟩ := (hs₀ _).mp a
  obtain ⟨_,_,l,m,u,⟨_,_,k,f,e⟩,z⟩ := bill.1 _ _ r t ((pay.places s p).mp q)
  exact ⟨_,_,(ts₀ p).mpr l,m,u,⟨_,_,k,(ts₀.coord p).mpr f,e⟩,
    fun _ _ t => z _ _ ((ts₀ p).mp t)⟩

include rows in
theorem OrdinaryCopy.agrees : Agrees b W₀ homes' tickets' := by
  intro v w j i m u a l t e q z
  obtain ⟨_,_,p,r⟩ := (hs₀ _).mp a
  have tick := (ts₀ p).mp z
  rcases pay.origins s p l with ⟨_,l',p'⟩|⟨_,_,p',path⟩
  · exact (ts₀ p').mpr (bill.2.2 _ _ _ _ _ _ r l' t e ((pay.places s p').mp q) tick)
  have pl := (pay.places s p').mp q
  have o := (l.pos pay.tgt.words).2
  have n := pay.old ((pay.map.eq _ _ _).mp p').2.1
  have ord := (pay.ord_copy s p').mp (pay.tgt.targets.target l)
  have r' := (rows.stays s pay.src n ord (fun h => SetTree.irrefl _
    (o.1 _ (e.down o t) _ h)) path).mpr r
  obtain ⟨_,_,pay',_⟩ := bill.1 _ _ r' t pl
  have y' := ((pay.places s p).mp (link_place l)).earlier pay.src.words e (pl.pos pay.src.words)
  obtain ⟨rfl,rfl⟩ := (bill.1.entry r t y' tick).2.2.2 _ _
    (bill.follow s pay.src rows r' path o t e y' pay')
  exact (ts₀ p').mpr pay'

#print axioms OrdinaryCopy.agrees

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
