import OneYTruth.WeakTR.PortRightStem

/-! Stair §2. In every least bad continuation the final 10 is consumed and only 8 may carry a mark. -/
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

def PairState (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (ι : N) (K : Class₂ A) (m : Obj A) :=
  GroundBase (ht₀:=ht₀) A M ι ∧ SidePair ht₀ A M ι ∧
    StringAt ht₀ M ι K (slot A 5) (slot A 6) (width ht₀ A M ι) m

theorem pair_step (book : Ledger ht₀ M t K)
    (base : GroundBase (ht₀:=ht₀) A M ι₀) (w : width ht₀ A M ι₀ = slot A 7)
    (p : FitsPanel A M ι₀ A.raw.zero (digit A 3) A.raw.zero)
    (st : Cheapest ht₀ A M ι₀ ι₁) : ∃ m, PairState ht₀ M ι₁ K m := by
  have tip : Register.Later (slot A 6) (width ht₀ A M ι₀) := w.symm ▸ slot_next A 6
  have side {i j r : ℕ} (ch : Seed.Chip (Seed.F M) i 2 r j 3)
      (v : 3 ≤ i) (q : 3 ≤ j) (n : i < 7) :=
    side_cell (ht₀:=ht₀) p ch v q (by rw [w];exact (slot_lt _ _ _).mpr n)
      (by rw [theta_width]; omega)
  have x := side (initial_x M) (by decide) (by decide) (by decide)
  have pay := ordinary_root ht₀ tip x.2.2 (slot_next A 1) x.1
  have mv : Motion ht₀ M ι₀ ι₁ (zero A) (tag₁ A) (slot A 3) (slot A 6) (count ht₀ A M ι₁) :=
    ⟨st.1.1,tip,pay,rfl⟩
  have fr := mv.extent.2.1
  have q : SidePair ht₀ A M ι₁ :=
    ⟨(side (initial_f M) (by decide) (by decide) (by decide)).keep fr
      ((slot_lt _ _ _).mpr (by decide)),
     (side (initial_g M) (by decide) (by decide) (by decide)).keep fr (slot_next A 5).1⟩
  have b := base.keep fr ((slot_lt _ _ _).mpr (by decide))
  rcases at_zero (numeral_ord A ((countNo ht₀ M).app ι₁)) with h|h
  · exact ⟨_,b,q,.inl ⟨rfl,(mv.extent.2.2 h.symm).symm⟩⟩
  obtain ⟨_,c⟩ := st.receipt s book h tip pay base.1 x.2.1
  exact ⟨_,b,q,.inr c⟩

theorem reduce_to_pair (book : Ledger ht₀ M t K)
    (bad : Bad (Work ht₀ A M) (num A A.raw.zero)) :
    ∃ i m, PairState ht₀ M i K m ∧ Bad (Work ht₀ A M) (num A i) := by
  obtain ⟨_,_,p⟩ := first_anchor ht₀ A M
  obtain ⟨j,e,g,h⟩ := take_stem ht₀ A M A.raw.zero (digit A 7)
    ((Local.Diagram.slot_le A 4 7).mpr (by decide)) p.2.1 p.1
  have q : Bad (Work ht₀ A M) (num A j) := by
    by_contra safe
    obtain ⟨z,a,c⟩ := initial_play s ht₀ M K
    exact c (bad_of_persists s (S:=Live ht₀ M j K) (right_low s A)
      (live_wide s book j) (live_turn s book e safe) ⟨_,bad,⟨p.1,p.2.1,g⟩,a⟩)
  obtain ⟨_,st⟩ := cheapest s q
  obtain ⟨_,k⟩ := pair_step s book h e g st
  exact ⟨_,_,k,st.2.1⟩

#print axioms pair_step
#print axioms reduce_to_pair

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
