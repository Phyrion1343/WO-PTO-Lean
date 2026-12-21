import OneYTruth.WeakTR.PortHeatOrigins

/-! Closure of the local region and its high and low endpoint conditions under heat. -/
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

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot

variable (rows : LocalRows b d f l₀ homes reds)
    (hs₀ : RepSet h homes homes') (rs₀ : RepSet h reds reds')
    (tgt : Frame d' p₂ W₀ l₂)
include rows hs₀ rs₀

theorem Burn.ends (p : Image h k y v) (hy : mem y homes) :
    EndsAt b W₀ homes' reds' v := by
  obtain ⟨_,loc,lo,hi⟩ := rows.2.1 _ hy
  have ord : Ordinary l₀ y := .inl loc.1
  have n := ((hot.map.eq _ _ _).mp p).1
  refine ⟨fun _ l => hot.stop s p ord (hot.low s rows p hy l.2).route (lo _ l),?_⟩
  intro j t pl
  rw [rs₀.at_image s hot.map p]
  rcases hot.classify s p (pl.ord hot.tab.words) with ⟨cy,_,lt,a⟩|⟨_,q⟩
  · obtain ⟨_,u⟩ := hot.map.full (.inl (n.down hot.map.count lt)) hot.map.first
    have home := (rows.at_heat s hot.src (hot.member p) cy hot.fire.2.2.1).mp hy
    refine ⟨_,hot.inserted_peak s p cy lt a u,(hs₀ _).mpr ⟨_,_,u,home⟩,?_⟩
    rw [rs₀.at_image s hot.map u]
    exact fun red => rows.red_end s hot.src red ⟨cy.2,hot.fire.2.2.1⟩ (hot.pivot_high s rows p hy cy)
  obtain ⟨z,e,m,a⟩ := hi _ ((hot.above s rows p hy q.route).mp t)
    ((hot.keep_place s p ord q).mp pl)
  obtain ⟨_,u⟩ := hot.map.full n (hot.earlier p e.1)
  exact ⟨_,hot.peak s p ord e q u,(hs₀ _).mpr ⟨_,_,u,m⟩,
    fun h => (rs₀ _).mpr ⟨_,_,u,a h⟩⟩

include tgt in
theorem Burn.localRows : LocalRows b d' W₀ l₂ homes' reds' := by
  refine ⟨?_,?_,?_⟩
  · intro v h
    obtain ⟨_,_,p,r⟩ := (rs₀ _).mp h
    exact (hs₀ _).mpr ⟨_,_,p,rows.1 _ r⟩
  · intro v h
    obtain ⟨_,y,p,r⟩ := (hs₀ _).mp h
    exact ⟨hot.map.bound s p,hot.normal s p (rows.2.1 _ r).2.1
      (hot.pivot_high s rows p r),hot.ends s rows hs₀ rs₀ p r⟩
  intro v w j a l n
  obtain ⟨_,y,k,_,p⟩ := hot.map.all s (tgt.prior _ _ _ l).1
  have e := (hot.ord_copy s p).mp a
  rw [hs₀.at_image s hot.map p]
  rcases hot.origins s p e l with ⟨i,z,q,t,g⟩|⟨rfl,_,_,g⟩
  · rw [hs₀.at_image s hot.map g]
    rcases SetTree.Build.compare _ _ (t.pos hot.src.words).2 hot.ord with h|h
    · obtain rfl := q.low hot.ord h
      exact rows.2.2 _ _ _ e t n
    rcases q with ⟨cy,_⟩|⟨_,rfl⟩
    · have cz := (heat_boundary hot.src hot.fire e t (h.symm.imp id Eq.symm)).mp cy
      exact (rows.at_heat s hot.src (hot.member p) cy hot.fire.2.2.1).trans
        (rows.at_heat s hot.src (hot.member g) cz hot.fire.2.2.1).symm
    exact rows.2.2 _ _ _ e t n
  exact (hs₀.at_image s hot.map g).symm

#print axioms Burn.localRows

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
