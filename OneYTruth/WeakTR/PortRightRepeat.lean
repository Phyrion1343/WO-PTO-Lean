import OneYTruth.WeakTR.PortRightDrop

/-! A payment at row zero copies the whole visible forest below a marked host as siblings. -/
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

structure Repetition (M : ℕ) (ι ι' : N) (D : Class₂ A)
    (d p f l x x' u' c b g e h b' g' e' h' : Obj A) : Prop where
  src : Matches ht₀ M ι D d p f l
  win : BlockMap D x d x' u'
  mv : Motion ht₀ M ι ι' (zero A) (zero A) x' u' c
  sm : AddressMap x d c b g e h
  lg : AddressMap x' u' c b' g' e' h'

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (rep : Repetition ht₀ M ι₀ ι₁ D d p₀ f l₀ x x' u' c b g e h b' g' e' h')
include rep

theorem Repetition.actual (z : Image g' k i v) : CopyTo ht₀ M ι₀ k i v :=
  (rep.mv.render s rep.lg).2 _ _ _ (rep.lg.origin s z)

theorem Repetition.ends (p : Twin D g g' i v) :
    mem i e ∧ Le (slot A 7) v ∧ mem v (width ht₀ A M ι₁) := by
  have l := Twin.ends rep.sm rep.lg p
  refine ⟨l.1,?_,(rep.mv.render s rep.lg).1 ▸ l.2⟩
  obtain ⟨k,y,z,t,q,m⟩ := p
  have lo := (rep.src.ends m).2.1
  rcases (rep.lg.coordinates q).2.2 with rfl|w
  · obtain rfl := rep.lg.pos.domain.single q (rep.lg.initial s (rep.lg.coordinates q).2.1)
    exact lo
  rcases at_zero ((rep.lg.coordinates q).1.ord rep.lg.count) with rfl|pos
  · obtain rfl := rep.lg.pos.domain.single q (rep.lg.initial s (rep.lg.coordinates q).2.1)
    exact lo
  have r := rep.lg.before s (rep.lg.original s (rep.lg.coordinates q).2.1)
    (rep.lg.origin s q) w (.inl pos)
  exact .inl (lo.up (member_ord (rep.lg.pos.ordinal rep.lg.order) l.2) r)

theorem Repetition.new_leg (z : D i j) (w : Image h k i v) (q : Le k c) (l : mem i d) :
    ∃ t, Twin D g g' v t ∧ CopyTo ht₀ M ι₀ k j t := by
  obtain ⟨_,y⟩ := rep.lg.full q (rep.win.into z l)
  exact ⟨_,Twin.copy s rep.sm rep.lg rep.win z w y,(rep.mv.render s rep.lg).2 _ _ _ y⟩


omit s [Nonempty R] [Nonempty O] in
theorem Repetition.base_copy (l : Le k c) : CopyTo ht₀ M ι₀ k (slot A 3) (slot A 3) :=
  rep.mv.freeze ((rep.src.ends rep.win.cut).2.1.down
    (member_ord (numeral_ord A _) (rep.src.ends rep.win.cut).2.2)
    ((slot_lt A 3 7).mpr (by decide))) l

omit rep s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem zero_le_leg (e : Leg M ι₀ r i j) : Le (zero A) r :=
  (at_zero (member_ord (omega_ord _) e.finite)).symm

#print axioms Repetition.ends

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
