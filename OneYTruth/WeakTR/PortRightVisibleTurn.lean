import OneYTruth.WeakTR.PortRightHiddenTurn

/-! Execute either internal payment. Ordinary copies and genuine heating retain every old history rank. -/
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
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.regular_turn (low : WRel D) (tab : WRel J)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
    (last : D u u') (tip : Register.Later u' (width ht₀ A M ι₀))
    (st : B.test (stepIndex M) ι₀ ι₁) (pos : mem (zero A) (count ht₀ A M ι₁)) :
    Follows ht₀ M ι₁ K (Diagram d p₀ f l₀) ∨
    (ResetAt (tag₂ A) f l₀ u ∧ Payment M ι₀ (zero A) (tag₁ A) (slot A 3)) := by
  have br := bd.clean s low last tip
  rcases bd.mt.cut s last tip br with ⟨i,y,n,q,b,p⟩|⟨i,y,n,q,k,b,p⟩|z
  · have mv : Motion ht₀ M ι₀ ι₁ (tag₁ A) (zero A) y u' (count ht₀ A M ι₁) :=
      ⟨st,tip,p,rfl⟩
    obtain ⟨_,_,_,step,mt,_,_,_,_,_,_,sm,lg,_,_,_,rfl,lab⟩ :=
      bd.mt.fired s low cl nums last q b mv pos
    obtain ⟨_,_,stats,tall⟩ := bd.mt.tall q
    have reg : RegularCut ht₀ M ι₀ (tag₁ A) (zero A) y := by
      refine .inr ⟨rfl,rfl,_,_,stats,?_⟩
      obtain ⟨_,_,rfl,_⟩ := stats
      exact (numeral_ord _ _).1 _ tall _ (z_one A)
    have r := bd.batch s low q last (bd.mt.frm.path _ _ _ (b.payment bd.mt.frm)) mv reg sm lg mt lab
    exact .inl ⟨_,step,_,_,_,_,_,_,twin_low s low _ _,sent_low s ht₀ _ _ tab _,rfl,r⟩
  · have mv : Motion ht₀ M ι₀ ι₁ (zero A) n y u' (count ht₀ A M ι₁) :=
      ⟨st,tip,p,rfl⟩
    obtain ⟨_,_,_,step,mt,_,_,_,_,_,_,sm,lg,_,_,_,rfl,lab⟩ :=
      bd.mt.paid s low cl nums last q br k b mv pos
    have r := bd.batch s low q last (bd.mt.frm.path _ _ _ b) mv (.inl rfl) sm lg mt lab
    exact .inl ⟨_,step,_,_,_,_,_,_,twin_low s low _ _,sent_low s ht₀ _ _ tab _,rfl,r⟩
  exact .inr z
#print axioms Board.regular_turn

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
