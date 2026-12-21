import OneYTruth.WeakTR.PortLiteralChain

/-! Descend by deleting the letters after the first new seam. The intervening letters 8 and 7 pay at the gate in column 3. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}


theorem WorkPath.retain (p : WorkPath m i) (w : Script.width m i = 6)
    (k : Inside (expr m i) 3) :
    ∃ j, WorkPath m j ∧ Script.width m j = 6 ∧ Fixes (expand (expr m i) 1) (expr m j) 6 := by
  obtain ⟨j,h,d⟩ := p.advance (by omega) (.inr k)
  have r : 6 ≤ Script.width m j := by
    rw [Script.width,d]
    rcases k with ⟨_,_,_,g⟩|⟨_,_,g⟩ <;>
      have a := left_of_hit g <;>
      rw [g.width,Nat.one_mul] <;> unfold last Script.width at * <;> omega
  rw [← d];exact h.six r

structure CSeed (S : ZeroY.Expr) : Prop where
  size : S.values.length = 6
  gate : Seed.Chip S 3 1 1 0 0
  five : Seed.Chip S 4 2 2 3 3
  six : GateAt S 5
  leg : par S 0 5 = some 4

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2400000 in
theorem prepare_six (m : ℕ) : ∃ j, WorkPath m j ∧ CSeed (expr m j) := by
  have w : 6 ≤ Script.width m 0 := by rw [Script.width,initial_expr,theta_width];omega
  obtain ⟨i,pi,wi,fi⟩ := WorkPath.six .start w
  rw [initial_expr] at fi
  have z := combine (frozen theta m) fi (by decide : 6 ≤ last theta) le_rfl
  have g := (show Seed.Chip theta 3 1 1 0 0 from ⟨rfl,rfl,rfl,by intros;omega⟩).keep z (by decide)
  have t := (show Seed.Chip theta 4 2 2 3 3 from ⟨rfl,rfl,rfl,by
    intro r a b;obtain rfl : r = 1 := by omega
    rfl⟩).keep z (by decide)
  have v := (show Seed.Chip theta 5 2 2 4 3 from ⟨rfl,rfl,rfl,by
    intro r a b;obtain rfl : r = 1 := by omega
    rfl⟩).keep z (by decide)
  have l : last (expr m i) = 5 := by unfold last;rw [← Script.width,wi]
  have h : Hot (expr m i) 3 1 4 := ⟨by decide,g.ht,g.top,by rw [l];exact v⟩
  obtain ⟨j,pj,wj,fj⟩ := pi.retain wi (.inr ⟨3,le_rfl,h.hit⟩)
  have c := h.seam (by decide : 0 < 1)
  rw [h.seam_eq,show h.atCol 0 = id from funext (cut h.hit).parentCopy_zero,l] at c
  have u : Seed.Chip (expr m j) 5 2 1 4 3 := c.keep fj (by decide)
  have f := combine (frozen (expr m i) 1) fj l.ge (by decide)
  have a := g.keep f (by decide)
  have b := t.keep f (by decide)
  have r : last (expr m j) = 5 := by unfold last;rw [← Script.width,wj]
  have y : Hit (expr m j) 0 1 3 := by
    change BadAt _ 0 1 (last _) 3
    rw [r]
    have b : (band (expr m j) 0 1).value 3 = 1 := a.tip
    have e : (band (expr m j) 0 1).difference 5 = 1 := u.tip
    have v : (band (expr m j) 0 1).forest.parent 5 = some 3 := u.inner _ (by decide) (by decide)
    simp only [Row.difference,v,b] at e
    refine ⟨v,?_⟩
    change (band (expr m j) 0 1).value 5 = (band (expr m j) 0 1).value 3 + 1
    omega
  obtain ⟨q,pq,wq,fq⟩ := pj.retain wj (.inl ⟨1,3,le_rfl,y⟩)
  have e := first_seam y le_rfl a (by rw [r];exact u.bottom : par (expr m j) 0 (last (expr m j)) = some 4)
  rw [r] at e
  have d := e.keep fq (by decide)
  have o := combine (frozen (expr m j) 1) fq r.ge (by decide)
  exact ⟨q,pq,wq,a.keep o (by decide),b.keep o (by decide),⟨d.ht,d.top⟩,d.bottom⟩

end


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
