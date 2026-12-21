import OneYTruth.WeakTR.PortLiteralRun

/-! The common column pattern in the positive successor of 1,3^(k+1) and the C₀ history. The first gate points outside the suffix. -/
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


structure Pattern (S : ZeroY.Expr) (a k n : ℕ) : Prop where
  left : 0 < a
  span : 0 < k
  size : S.values.length = a+(n+1)*k
  gate : Seed.Chip S a 1 1 0 0
  link : ∀ j, j < n → Seed.Chip S (a+(j+1)*k) (j+2) 1 (a+j*k) (a+j*k)
  bud : ∀ j, j ≤ n → ∀ x, 0 < x → x < k →
    Seed.Chip S (a+j*k+x) (j+2) 2 (a+j*k) (a+j*k)

theorem Fives.pattern (r : Fives S k) (n : ℕ) : Pattern (expand S n) 3 k n := by
  have e := r.ends
  have v := r.pos
  let h := r.heats
  have u : last S - 3 = k := by omega
  have t (j) : h.atCol j 3 = 3+j*k := by rw [h.shift _ le_rfl,u]
  refine ⟨by decide,v,?_,r.gate.keep (frozen S n) h.lt,?_,?_⟩
  · rw [h.hit.width,Nat.succ_mul]
    change last S+n*(last S-3) = _
    rw [u];omega
  · intro j b
    have p := h.seam b
    rw [t,t,Nat.add_comm 1] at p
    exact p
  intro j b x a l
  have p := h.lifted (r.leaves (3+x) (by omega) (by omega)) b (by omega)
  rw [h.shift _ (by omega : 3 ≤ 3+x),u,t,Nat.add_comm 1,
    show 3+x+j*k=3+j*k+x by omega] at p
  exact p

structure Threes (S : ZeroY.Expr) (k : ℕ) : Prop where
  pos : 0 < k
  size : k ≤ S.values.length
  root : ht S 0 = 0
  tip : Seed.top S 0 = 1
  leaf : ∀ x, 0 < x → x < k → BaseCap S 0 x

theorem Threes.pattern (r : Threes S (k+1)) (v : 0 < k) (e : S.values.length = k+1)
    (n : ℕ) : Pattern (expand S (n+1)) k k n := by
  have u : last S = k := by unfold last;omega
  have d := r.leaf (last S) (by omega) (by omega)
  have h := d.hit rfl
  have t (j) : column h j 0 = j*k := by
    rw [column,(cut h).parentCopy_bad _ (le_refl 0)];change 0+j*(last S-0) = _;rw [u];simp
  have w (j) : column h (j+1) 0 = k+j*k := by rw [t,Nat.succ_mul,Nat.add_comm]
  refine ⟨v,v,?_,?_,?_,?_⟩
  · rw [h.width,e];simp
  · have p := Low.seam h d (Nat.succ_pos n)
    simp only [t,Nat.zero_add,Nat.zero_mul,Nat.one_mul] at p
    exact p
  · intro j b
    have p := Low.seam h d (Nat.succ_lt_succ b)
    rw [w,w] at p
    exact p
  intro j b x a l
  have p := Low.child h d (r.leaf x a (by omega)) (by omega) (Nat.succ_le_succ b)
  have z : column h (j+1) x = k+j*k+x := by
    rw [column,(cut h).parentCopy_bad _ a.le]
    change x+(j+1)*(last S-0) = _
    rw [u,Nat.sub_zero,Nat.succ_mul];omega
  rw [w,z] at p
  exact p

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
