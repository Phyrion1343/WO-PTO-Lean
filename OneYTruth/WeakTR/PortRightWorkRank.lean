import OneYTruth.WeakTR.PortRightCheapest

/-! Section 7.2. Rank the good work histories simultaneously and record the actual shorter child at a reset. -/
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

abbrev Ledger (ht₀ : ModelOf numberTruth B.test B.sets) (m : ℕ) (t : Obj A) (K : Class₂ A) :=
  Ranking (Work ht₀ A m) (omega A) t K

theorem work_ranks (ht₀ : ModelOf numberTruth B.test B.sets) (A : Numbers B) (m : ℕ) :
    ∃ (t : Obj A) (K : Class₂ A), Ledger ht₀ m t K :=
  rank s (J:=Work ht₀ A m) (work_low s ht₀ A m) (omega A)

theorem follow_work (book : Ledger ht₀ M t K) (p : K (num A ι₀) x)
    (step : WorkStep ht₀ A M ι₀ ι₁) : ∃ y, K (num A ι₁) y ∧ mem y x := by
  have r := (work_eq ht₀ A M _ _).mpr step
  obtain ⟨_,f,_⟩ := book.valid _ _ p
  obtain ⟨a,v⟩ := book.assigns _ (full A ι₁) (fun h =>
    f ((Bad.iff_step s (J:=Work ht₀ A M) (work_low s ht₀ A M)).mpr ⟨_,r,h⟩))
  exact ⟨a,v,book.dec _ _ _ _ r p v⟩

omit s [Nonempty R] [Nonempty O] in
theorem Cheapest.previous (h : Cheapest ht₀ A M ι₀ ι₁)
    (pos : mem (zero A) (count ht₀ A M ι₁)) :
    ∃ p, B.test (stepIndex M) ι₀ p ∧ (countNo ht₀ M).app ι₁ = A.raw.S ((countNo ht₀ M).app p)
      ∧ ¬Bad (Work ht₀ A M) (num A p) := by
  rcases A.pred ((countNo ht₀ M).app ι₁) with e|⟨k,e⟩
  · unfold count at pos
    rw [e] at pos
    exact (SetTree.zero _ _ pos).elim
  obtain ⟨p,c,l⟩ := choose_count ht₀ M _ _ k h.1.1
  refine ⟨p,c,by rw [l,e],h.smaller c ?_⟩
  unfold count
  rw [← e,l]
  exact (SetTree.successor _ _ _).mpr (.inr rfl)

omit s [Nonempty R] [Nonempty O] in
theorem Cheapest.issue (h : Cheapest ht₀ A M ι₀ ι₁) (book : Ledger ht₀ M t K)
    (pos : mem (zero A) (count ht₀ A M ι₁))
    (tip : Register.Later u (width ht₀ A M ι₀))
    (pay : Payment M ι₀ (zero A) r (slot A 3)) :
    ∃ p b w, num A (Script.Internal.plus ht₀ A (digit A 3) b) = u ∧
      MatchTail A M p ι₁ (digit A 3) b ∧ K (num A p) w := by
  obtain ⟨p,c,e,f⟩ := h.previous pos
  obtain ⟨w,k⟩ := book.assigns _ (full A p) f
  obtain ⟨_,_,_,z,_,q,g⟩ := pay
  obtain rfl := SetTree.injective A z
  obtain rfl := SetTree.injective A q
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord A).1 _ (full A _) _ tip.1)
  obtain ⟨b,l,t⟩ := match_start ht₀ A _ _ _ _ _ _ _ h.1.1 c e (succ_eq tip) g
  exact ⟨p,b,w,congrArg _ l,t,k⟩

#print axioms Cheapest.issue

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
