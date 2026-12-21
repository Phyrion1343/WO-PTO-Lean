import OneYTruth.WeakTR.PortLiteralPattern

/-! Every column of a heated group belongs to the basin. The two realizations agree after dropping the unequal prefixes. -/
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


theorem split_interval (l : a ≤ y) (v : y < a+(n+1)*k) (u : 0 < k) :
    ∃ j x, j ≤ n ∧ x < k ∧ y = a+j*k+x := by
  have g := Nat.div_add_mod (y-a) k
  rw [Nat.mul_comm] at g
  refine ⟨(y-a)/k,(y-a)%k,?_,Nat.mod_lt _ u,by omega⟩
  have q : (y-a)/k < n+1 := (Nat.div_lt_iff_lt_mul u).mpr (by omega)
  omega

theorem Pattern.covers (h : Pattern S a k n) : Basin S 0 a S.values.length := by
  refine ⟨h.left,by rw [h.size];omega,le_rfl,?_⟩
  intro y l v
  rw [h.size] at v
  obtain ⟨j,x,w,u,rfl⟩ := split_interval l v h.span
  rcases Nat.eq_zero_or_pos x with rfl|xp
  · cases j with
    | zero =>
      rw [zero_mul,Nat.add_zero,Nat.add_zero]
      exact .inl ⟨⟨h.gate.ht,h.gate.top⟩,h.gate.bottom⟩
    | succ j => exact .inr ⟨_,Nat.le_add_right _ _,(h.link j w).bottom⟩
  exact .inr ⟨_,Nat.le_add_right _ _,(h.bud j w _ xp u).bottom⟩

theorem Pattern.transport (h : Pattern S a k n) (t : Pattern T (a+b) k n) :
    Seed.SameTail S T a b := by
  refine ⟨h.covers.2.1,by rw [h.size,t.size];omega,?_⟩
  intro y l v
  rw [h.size] at v
  obtain ⟨j,x,w,u,rfl⟩ := split_interval l v h.span
  rcases Nat.eq_zero_or_pos x with rfl|xp
  · cases j with
    | zero =>
      rw [zero_mul,Nat.add_zero,Nat.add_zero]
      refine Prod.ext (t.gate.ht.trans h.gate.ht.symm) (Prod.ext (t.gate.top.trans h.gate.top.symm) ?_)
      funext i
      change localRef _ (par _ _ _) = localRef _ (par _ _ _)
      rw [t.gate.all_rows,h.gate.all_rows]
      split
      · simp [localRef,h.left,t.left]
      rfl
    | succ j =>
      have g := t.link j w
      rw [show a+b+(j+1)*k=a+(j+1)*k+b by omega,show a+b+j*k=a+j*k+b by omega] at g
      exact (h.link j w).same_sign g
  have g := t.bud j w _ xp u
  rw [show a+b+j*k+x=a+j*k+x+b by omega,show a+b+j*k=a+j*k+b by omega] at g
  exact (h.bud j w _ xp u).same_sign g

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
