import OneYTruth.WeakTR.PortRightPrune

/-! Both genuine macro moves transport exactly the same table of real histories. -/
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

theorem Board.batch (low : WRel D) (cut : D x x') (last : D u u')
    (path : Trace (lookup p₀) u x) (mv : Motion ht₀ M ι₀ ι₁ a r x' u' c)
    (reg : RegularCut ht₀ M ι₀ a r x')
    (sm : AddressMap x u c b g e h) (lg : AddressMap x' u' c b' g' e' h')
    (mt : NextMatch ht₀ M ι₁ (Twin D g g') (Diagram e p₁ W₀ l₁))
    (lab : Labels l₀ g e l₁) :
    Board (ht₀:=ht₀) M ι₁ K (Twin D g g') (Sent ht₀ M ι₀ J g') e p₁ W₀ l₁ := by
  obtain ⟨_,_,_,_,eq,v⟩ := mt
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  have jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c a r b g e h b' g' e' h' :=
    ⟨bd.mt,low,cut,last,mv,sm,lg⟩
  have br := bd.clean s low last mv.fin
  have sh : Shipment ht₀ M ι₀ ι₁ K D J l₀ l₁ x u x' u' c a r b g e h b' g' e' h' := by
    refine ⟨bd.prune s low last mv.fin,jt.win,mv,reg,sm,lg,(bd.mt.ends cut).2.1,
      fun p => bd.safe_cut s low cut (fun _ t _ => br.2 _ (path.trans t)) p,?_,v.frm.data.single⟩
    rintro i k y m t ⟨_,l⟩
    exact ⟨_,lab.get.mpr ⟨sm.bound s (sm.origin s t),_,_,t,l⟩⟩
  exact ⟨v,sh.receive s (fun _ n => bd.mt.frm.mark (bd.mt.frm.tree.ord.1 _ br.1.1 _ n))⟩
#print axioms Board.batch

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
