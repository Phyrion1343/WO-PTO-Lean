import OneYTruth.WeakTR.PortSingleBoard

/-! End of the work-segment proof. Each finite member of the cofinal family has a well-founded work history. -/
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
open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}


theorem pair_good (book : Ledger ht₀ M t K) (p : PairState ht₀ M ι₀ K m) :
    ¬Bad (Work ht₀ A M) (num A ι₀) := by
  intro bad
  have om : IsOrd m := p.2.2.elim (fun ⟨h,_⟩ => h.symm ▸ zero_ord _) (fun h => h.cost.1)
  obtain ⟨_,_,_,_,_,_,cfg,frm⟩ := remainder s om
  obtain ⟨cap,lim⟩ := Forest.plus s (numeral_ord A (digit A 1)) book.ord
  obtain ⟨_,bk⟩ := directory s (omega_ord A)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,v,rs⟩ := reserve s bk (full A (digit A 1)) cap
  have high := (rs.frozen.coord _).mpr ⟨v,lim.ord⟩
  exact (rs.single_good s cfg frm)
    (bad_of_persists s (S:=Live ht₀ M K) (single_run_low s _) (live_wide s book)
      (persists s book lim rs.frozen.ord high) ⟨_,bad,p.1,initial_board s p cfg frm⟩)

theorem work_good (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (A : Numbers B) :
    ¬Bad (Work ht₀ A M) (num A A.raw.zero) := by
  intro bad
  obtain ⟨_,_,book⟩ := work_ranks s ht₀ A M
  obtain ⟨_,_,p,b⟩ := reduce_to_pair s book bad
  exact pair_good s book p b

#print axioms pair_good
#print axioms work_good

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
