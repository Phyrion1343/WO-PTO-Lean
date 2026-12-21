import OneYTruth.WeakTR.PortSinglePrune

/-! Both copies of the first row lie on the same side of every physical cut. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (zero A) s₀ b g e h b' g' e' h')
include jt

variable (pay : OrdinaryCopy d p₀ f l₀ u x r c t b g h e p₂ W₀ l₂)
    (tight : ∀ k m, lookup t k m → Register.Later m r)
variable (cut₀ : Boundary s₀ r)
include pay tight cut₀

theorem JointStep.cold_link (t₀ : Image g k i v) (q : Image g' k j w) (d₀ : D i j)
    (r₀ : Link W₀ a v y) :
    ∃ z t, Twin D g g' y z ∧ Level t a ∧ Leg M ι₁ t w z := by
  have l := (jt.sm.coordinates t₀).1
  have n := (jt.sm.coordinates t₀).2.1
  have h₀ := jt.actual s q
  have side {z : Obj A} (e₀ : i ≠ x ∨ Le r a ∨ k = zero A)
      (p : Link f a i z) (h₁ : Image h k z y) :
      ∃ z t, Twin D g g' y z ∧ Level t a ∧ Leg M ι₁ t w z := by
    obtain ⟨_,_,b₀,m₁,f₀⟩ := jt.src.at_real d₀ p
    obtain ⟨_,a₀,c₀⟩ := jt.new_leg s b₀ h₁ l ((jt.sm.eq _ _ _).mp h₁).2.1
    exact ⟨_,_,a₀,m₁,jt.mv.ordinary_leg h₀ c₀ l (jt.win.into d₀ n)
      (e₀.imp (fun b e => b (jt.src.inj (e ▸ d₀) jt.cut)) (Or.imp_left (cut₀.test m₁ (pay.steps s).position (p.pos pay.src.words).2).mp)) f₀⟩
  by_cases o : k = zero A ∨ i ≠ x
  · obtain ⟨_,a,b⟩ := (pay.mirror s t₀ o _ _).mp r₀
    exact side (o.elim (fun z => .inr (.inr z)) .inl) a b
  have pos := (at_zero (l.ord jt.sm.count)).resolve_left (fun z => o (.inl z.symm))
  obtain rfl : i = x := Classical.byContradiction fun e => o (.inr e)
  obtain ⟨k',l'⟩ := precedes (l.up (omega_ord _) jt.sm.copies) pos
  obtain ⟨m,b₀⟩ := pay.lst.2.2.1 _ ⟨pos,l⟩
  have w₀ := tight _ _ b₀
  obtain rfl := jt.src.single d₀ jt.cut
  rcases (pay.split s t₀ pos l' b₀ _ _).mp r₀ with ⟨b,_,a₀,h₁⟩|⟨m₀,a₀⟩
  · obtain ⟨_,_,b₁,m₁,f₀⟩ := jt.src.at_real jt.last a₀
    obtain ⟨l₀,n₀,_⟩ := (jt.sm.eq _ _ _).mp h₁
    obtain ⟨_,a₁,c₀⟩ := jt.new_leg s b₁ h₁ l₀ n₀
    exact ⟨_,_,a₁,m₁,jt.mv.ordinary_seam h₀ c₀ l l'
      (cut₀.below m₁ (pay.steps s).position (a₀.pos pay.src.words).2 (b.up (pay.steps s).position w₀.1)) f₀⟩
  have lt := (a₀.pos pay.src.words)
  exact side (.inr (.inl (Prices.later_le w₀ lt.2 m₀ (pay.steps s).position))) a₀
    (jt.sm.fixed l (jt.src.frm.prior _ _ _ a₀).2)

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
