import OneYTruth.WeakTR.PortRightShipment

/-! Transfer exact coverage across one complete batch, including all old hidden descendants. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (sh : Shipment ht₀ M ι₀ ι₁ K D J l₀ l₁ x u x' u' c a r b g e h b' g' e' h')
include sh

theorem Shipment.hidden (p : HiddenAt J y) (v : Image g' k y z) :
    HiddenAt (Sent ht₀ M ι₀ J g') z := by
  obtain ⟨w,t,n,g₀,l,r₀⟩ := p
  obtain ⟨_,_,_,_,q,r⟩ := sh.stock.ticket g₀
  have h₀ := sh.lg.coordinates v
  have wn := r.down sh.lg.ord (q.limit.1 _ q.bounds.2.1 _ q.bounds.1)
  have cut : k = zero A ∨ Le x' w := by
    rcases h₀.2.2 with k|n'
    · exact .inl k
    rcases SetTree.Build.compare _ _ (member_ord sh.lg.ord sh.lg.first)
        (member_ord sh.lg.ord wn) with d|d|d
    · exact .inr (.inl d)
    · exact .inr (.inr d)
    exact (opposite (member_ord sh.lg.ord h₀.2.1) n'
      ((sh.closed g₀ d).down (member_ord sh.lg.ord sh.lg.first) r₀)).elim
  obtain ⟨_,a₀,_⟩ := sh.lg.total h₀.1 wn cut
  obtain ⟨_,_,a₁,b₁,c₁⟩ := sh.tile g₀ a₀
  have mv := (sh.mv.render s sh.lg).2 _ _ _ (sh.lg.origin s v)
  exact ⟨_,_,_,a₁,sh.mv.incl b₁ mv l,sh.mv.strict mv c₁ r₀⟩

theorem Shipment.receive (has : ∀ i, mem i u → ∃ m, MarkAt l₀ i m) :
    Stock ht₀ M ι₁ K (Twin D g g') (Sent ht₀ M ι₀ J g') l₁ (width ht₀ A M ι₁) := by
  refine ⟨sent_single sh.stock.single sh.lg,?_,?_,?_⟩
  · rintro y t ⟨_,_,_,_,_,_,tile,p,l,n,rfl⟩
    obtain ⟨_,_,⟨q,v⟩,m₀,r,t⟩ := sh.stock.ticket p
    obtain ⟨_,i₀,j₀⟩ := Twin.preimage sh.sm sh.lg sh.win v q tile
    have a₀ := sh.send s tile p r t l n
    exact ⟨_,_,_,_,rfl,j₀,sh.mark i₀ m₀,a₀,a₀.bounds.2.2⟩
  · rintro i y m ⟨k,a₀,b₀,l,n,v⟩ t z
    have q := (sh.sm.coordinates l).2.1
    obtain ⟨_,m₀⟩ := has _ q
    obtain rfl := t.unique sh.single (sh.mark l m₀)
    obtain ⟨_,_,a₁⟩ := sh.stock.opened ⟨q,v⟩ m₀ z
    obtain ⟨_,_,a₂,_⟩ := sh.tile a₁ n
    exact ⟨_,a₂⟩
  intro z l t
  obtain ⟨_,p⟩ := (sh.lg.pos.onto z).mp ((sh.mv.render s sh.lg).1.symm ▸ t)
  obtain ⟨k,y,rfl,_,n,q⟩ := (sh.lg.tiles _).mp (sh.lg.pos.domain.domain p)
  have j₀ : Le (slot A 7) y := by
    rcases q with rfl|b₀
    · obtain rfl := sh.lg.pos.domain.single p (sh.lg.initial s n)
      exact l
    exact sh.start.chain b₀ (member_ord sh.lg.ord n)
  rcases sh.stock.cover j₀ n with ⟨i,m₀,v⟩|b₀
  · obtain ⟨_,_,b₁⟩ := Twin.preimage sh.sm sh.lg sh.win v m₀ p
    exact .inl ⟨_,b₁⟩
  exact .inr (sh.hidden s b₀ p)

#print axioms Shipment.receive

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
