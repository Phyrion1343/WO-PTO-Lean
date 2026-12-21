import OneYTruth.WeakTR.PortRightOrdinary

/-! Synchronized address maps for the visible forest and the whole numerical mountain. -/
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

structure JointStep (M : ℕ) (ι ι' : N) (D : Class₂ A)
    (d p f l x u x' u' c a r b g e h b' g' e' h' : Obj A) : Prop where
  src : Matches ht₀ M ι D d p f l
  low : WRel D
  cut : D x x'
  last : D u u'
  mv : Motion ht₀ M ι ι' a r x' u' c
  sm : AddressMap x u c b g e h
  lg : AddressMap x' u' c b' g' e' h'

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c a r b g e h b' g' e' h')
include jt

omit s [Nonempty R] [Nonempty O] in
theorem JointStep.win : BlockMap D x u x' u' :=
  ⟨jt.low,jt.src.single,fun _ n => jt.src.all _ (jt.src.frm.tree.ord.1 _
    (jt.src.ends jt.last).1 _ n),fun h => (jt.src.order h jt.last).mp,
    fun p q => jt.src.order p q,jt.cut⟩

theorem JointStep.actual (z : Image g' k i v) : CopyTo ht₀ M ι₀ k i v :=
  (jt.mv.render s jt.lg).2 _ _ _ (jt.lg.origin s z)

theorem JointStep.ends (p : Twin D g g' i v) :
    mem i e ∧ Le (slot A 7) v ∧ mem v (width ht₀ A M ι₁) := by
  have l := Twin.ends jt.sm jt.lg p
  refine ⟨l.1,?_,(jt.mv.render s jt.lg).1 ▸ l.2⟩
  obtain ⟨k,y,z,t,q,m⟩ := p
  have lo := (jt.src.ends m).2.1
  rcases (jt.lg.coordinates q).2.2 with rfl|w
  · obtain rfl := jt.lg.pos.domain.single q (jt.lg.initial s (jt.lg.coordinates q).2.1)
    exact lo
  rcases at_zero ((jt.lg.coordinates q).1.ord jt.lg.count) with rfl|pos
  · obtain rfl := jt.lg.pos.domain.single q (jt.lg.initial s (jt.lg.coordinates q).2.1)
    exact lo
  have r := jt.lg.before s (jt.lg.original s (jt.lg.coordinates q).2.1)
    (jt.lg.origin s q) w (.inl pos)
  exact .inl (lo.up (member_ord (jt.lg.pos.ordinal jt.lg.order) l.2) r)

theorem JointStep.new_leg (z : D i j) (w : Image h k i v) (q : Le k c) (l : mem i u) :
    ∃ t, Twin D g g' v t ∧ CopyTo ht₀ M ι₀ k j t := by
  obtain ⟨_,y⟩ := jt.lg.full q (jt.win.into z l)
  exact ⟨_,Twin.copy s jt.sm jt.lg jt.win z w y,(jt.mv.render s jt.lg).2 _ _ _ y⟩

#print axioms JointStep.ends

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
