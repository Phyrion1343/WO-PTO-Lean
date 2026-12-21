import OneYTruth.WeakTR.PortRightPlace

/-! Uniqueness of the internal enumeration identifies all copied addresses with the genuine ones. -/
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
variable (mv₀ : Motion ht₀ M ι₀ ι₁ a r x u c)
include mv₀


theorem Motion.agrees (lg : Layout x u c d g e) :
    ∀ i z, lookup g z i → PlaceAt ht₀ M ι₀ z i := by
  let P (i : Obj A) := ∀ z, lookup g z i → PlaceAt ht₀ M ι₀ z i
  have low : Wide P := by
    intro X Γ p i₀
    exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (Defined.arithmetic s ((Expr.const _ g).entry h1 (i₀.comp (m1.ground B))))
      (place_low s ht₀ M ι₀ h1 (i₀.comp (m1.ground B)))))
  intro i
  refine Wide.induct s (P:=P) low ?_ i
  intro j ih z p
  have n := lg.pos.domain.domain p
  obtain ⟨v,b⟩ := mv₀.exists_place ((lg.tiles _).mp n)
  suffices j = v by rwa [this]
  apply SetTree.ext
  intro y
  constructor
  · intro l
    obtain ⟨w,m,q,t⟩ := (lg.pos.predecessors _ _ p _).mp l
    exact (mv₀.lt_iff lg m n (ih y l w t) b).mp q
  intro l
  have h : mem v (width ht₀ A M ι₁) := by
    obtain ⟨_,_,rfl,b⟩ := b
    exact mv₀.target ((lg.tiles _).mp n) b
  obtain ⟨k,t,a,u'⟩ := mv₀.onto ((numeral_ord A _).1 _ h _ l)
  have w : PlaceAt ht₀ M ι₀ (pair k t) y := ⟨_,_,rfl,u'⟩
  have m := (lg.tiles _).mpr a
  obtain ⟨j',p',_⟩ := lg.pos.at_point m
  have r := (lg.pos.lt lg.order p' p).mpr ((mv₀.lt_iff lg m n w b).mpr l)
  rwa [← place_single ht₀ M ι₀ (ih _ r _ p') w]

theorem Motion.render (lg : AddressMap x u c d g e h) :
    e = width ht₀ A M ι₁ ∧ ∀ k i v, Image h k i v → CopyTo ht₀ M ι₀ k i v := by
  have t := mv₀.agrees s lg.toLayout
  constructor
  · apply SetTree.ext
    intro y
    refine (lg.pos.onto _).trans ?_
    constructor
    · rintro ⟨z,p⟩
      obtain ⟨_,_,rfl,r⟩ := t _ _ p
      exact mv₀.target ((lg.tiles _).mp (lg.pos.domain.domain p)) r
    intro l
    obtain ⟨_,_,a,b⟩ := mv₀.onto l
    obtain ⟨_,p,_⟩ := lg.pos.at_point ((lg.tiles _).mpr a)
    rw [← place_single ht₀ M ι₀ (t _ _ p) ⟨_,_,rfl,b⟩]
    exact ⟨_,p⟩
  intro k i v p
  obtain ⟨l,_,⟨m,rfl⟩|⟨_,r⟩⟩ := (lg.eq _ _ _).mp p
  · exact mv₀.freeze m l
  obtain ⟨_,_,a,b⟩ := t _ _ r
  obtain ⟨rfl,rfl⟩ := pair_split a
  exact b
#print axioms Motion.render

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
