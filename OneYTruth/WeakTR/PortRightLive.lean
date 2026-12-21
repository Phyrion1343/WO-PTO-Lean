import OneYTruth.WeakTR.PortRightClear

/-! Persistence of the actual bad region through visible moves and complete final segments. -/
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
open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

theorem live_wide (book : Ledger ht₀ M t K) (i : N) : Wide (Live ht₀ M i K) := by
  intro X Γ x x₀
  refine Defined.exN ?_
  intro Y Δ π h j u
  have y := plain s u
  refine (Bad.wide s (J:=Work ht₀ A M) (work_low s ht₀ A M) (Expr.num A u)).and
    ((anchored_def s ht₀ M A i y).and ?_)
  have q : Defined B Δ (fun v => Mounted ht₀ M (j v) K (x (π v)) (width ht₀ A M (j v))) := by
    refine (y.apply (widthNo ht₀ M)).use (P:=fun v k =>
      Mounted ht₀ M (j v) K (x (π v)) (num A k)) ?_
    intro Z Θ ρ k f a
    exact mounted_def s ht₀ M (y.comp f) book.wide (x₀.comp ((h.trans f).ground B)) (Expr.num A a)
  exact q.congr (fun _ => (result_iff s).symm)

theorem live_turn (book : Ledger ht₀ M t K) (w : width ht₀ A M ι₂ = slot A 7)
    (safe : ¬Bad (Work ht₀ A M) (num A ι₂)) : Persists RightMove (Live ht₀ M ι₂ K) := by
  rintro _ ⟨i,b,q,_,_,_,_,_,_,low,tab,rfl,bd⟩
  have lt : mem (slot A 7) (width ht₀ A M i) := by
    rcases q.2.1 with h|h
    · exact h
    have e := SetTree.injective A (w.trans h)
    exact (safe (twin_bad s ht₀ M (panel_tail ht₀ A _ _ _ _ _ q.2.2
      ((add_start ht₀ A _).trans e)) b)).elim
  obtain ⟨j,st⟩ := cheapest s b
  obtain ⟨_,tip⟩ := precedes (full _ _) ((numeral_ord _ _).1 _ lt _ ((slot_lt _ 0 7).mpr (by decide)))
  have r := q.keep w (frozen_size ht₀ st.1.1 tip) lt
  obtain ⟨scene,nums,cl⟩ := SetTree.closed (omega A)
  rcases bd.turn s low tab cl nums book st q.1.1 lt with ⟨_,mv,h⟩|⟨_,_,_,mv,l,h⟩
  · exact ⟨_,mv,_,st.2.1,r,h⟩
  exact ⟨_,mv,clear_base s book w l st.2.1 r h⟩

#print axioms live_turn
#print axioms live_wide
end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
