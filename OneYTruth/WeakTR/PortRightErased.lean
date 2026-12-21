import OneYTruth.WeakTR.PortRightVisibleTurn

/-! The unchanged stock of any retained prefix, and the visible zero-copy step. -/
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
omit s [Nonempty R] [Nonempty O] in
theorem Stock.kept (p : Stock ht₀ M ι₀ K D J l₀ u)
    (fr : Frozen ht₀ M ι₀ ι₁ u)
    (labels : ∀ {i x m}, D i x → (MarkAt l₀ i m ↔ MarkAt l₁ i m)) :
    Stock ht₀ M ι₁ K D J l₁ u := by
  refine ⟨p.single,?_,fun d t => p.charge d ((labels d).mpr t),p.cover⟩
  intro x y t
  obtain ⟨_,_,_,_,rfl,d,q,v,l⟩ := p.read t
  exact ⟨_,_,_,_,rfl,d,(labels d).mp q,v.hold fr l,l⟩

variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.zero_turn (low : WRel D) (tab : WRel J)
    (last : D u u') (tip : Register.Later u' (width ht₀ A M ι₀))
    (st : B.test (stepIndex M) ι₀ ι₁) (z : count ht₀ A M ι₁ = zero A) :
    Follows ht₀ M ι₁ K (Diagram d p₀ f l₀) := by
  have br := bd.clean s low last tip
  have size : width ht₀ A M ι₁ = u' := by
    have step (a r x) (p : Payment M ι₀ a r x) :=
      (show Motion ht₀ M ι₀ ι₁ a r x u' (count ht₀ A M ι₁) from ⟨st,tip,p,rfl⟩).extent.2.2 z
    rcases bd.mt.cut s last tip br with ⟨_,_,_,_,_,p⟩|⟨_,_,_,_,_,_,p⟩|⟨_,p⟩ <;> exact step _ _ _ p
  have fr := frozen_size ht₀ st tip
  obtain ⟨_,step,⟨_,_,_,rfl,_,_,lab⟩,_,_,_,_,eq,tgt⟩ := bd.mt.erase s last fr br
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  refine ⟨_,step,_,_,_,_,_,_,trim_low s low _,tab,rfl,tgt,?_⟩
  rw [size]
  apply (bd.prune s low last tip).kept fr
  intro i x m p
  exact ⟨fun ⟨_,h⟩ => ⟨_,lab.get.mpr ⟨p.1,h⟩⟩,
    fun ⟨_,h⟩ => ⟨_,(lab.get.mp h).2⟩⟩
#print axioms Board.zero_turn

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
