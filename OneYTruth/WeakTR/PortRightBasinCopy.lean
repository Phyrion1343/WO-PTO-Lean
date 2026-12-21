import OneYTruth.WeakTR.PortRightImprint

/-! Ordinary and heated moves keep every copied hidden history, including references outside the copied block. -/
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

variable (bas : Basin S x a b)
include bas

theorem Basin.cold (h : Hit S 0 k c) (w : b ≤ last S) (l : c < a) (u : j ≤ n) :
    Imprint S (expand S n) x a b (j*(last S-c)) (column h j) := by
  have p := bas.1
  refine ⟨?_,Cold.mono h j,fun _ q => Cold.move h (l.le.trans q),
    fun _ _ r => (Cold.profile h u (r.trans_le w)).1,
    fun _ _ r => (Cold.profile h u (r.trans_le w)).2,
    fun _ q r => Cold.leg h u (r.trans_le w) (.inl (l.trans_le q).ne'),?_⟩
  · rw [h.width];exact Nat.add_le_add w (Nat.mul_le_mul_right _ u)
  exact (Cold.mono h j p).trans_eq (Cold.move h l.le)

theorem Basin.hot (h : Hot S c H p) (w : b ≤ last S) (l : c < a) (u : j ≤ n) :
    Imprint S (expand S n) x a b (j*(last S-c)) (h.atCol j) := by
  have mono : StrictMono (h.atCol j) := fun _ _ d => RootIndexed.parentCopy_strict_mono _ j d
  refine ⟨?_,mono,fun _ q => h.shift j (l.le.trans q),?_,
    fun _ _ r => h.tip u (r.trans_le w),
    fun _ q r => h.side_row u (r.trans_le w) (bas.avoids h l q r),?_⟩
  · rw [h.hit.width];exact Nat.add_le_add w (Nat.mul_le_mul_right _ u)
  · intro y q r
    rw [h.height u (r.trans_le w),if_neg (bas.avoids h l q r)]
  exact (mono bas.1).trans_eq (h.shift j l.le)

theorem Basin.still (w : b ≤ last S) (l : last S ≤ (expand S n).values.length) :
    Imprint S (expand S n) x a b 0 id := by
  have t := frozen S n
  exact ⟨w.trans l,strictMono_id,fun _ _ => rfl,
    fun _ _ r => (t.height (r.trans_le w)).symm,fun _ _ r => (t.topValue (r.trans_le w)).symm,
    fun _ _ r i => by simp only [id_eq,Option.map_id];exact ((t.rows i).2 _ (r.trans_le w)).symm,
    bas.1⟩

#print axioms Basin.cold
#print axioms Basin.hot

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
