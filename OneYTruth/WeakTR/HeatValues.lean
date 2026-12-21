import OneYTruth.WeakTR.FirstHeat

/-! Numerical check of the payment after heating. Recover the numbers from the actual transported parents. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

abbrev valAt (s : ZeroY.Expr) (r : ℕ) := (band s 0 r).value

theorem value_add (d : par s i x = some y) :
    valAt s i x = valAt s (i+1) x + valAt s i y := by
  have k := (band s 0 i).parent_values d
  change (band s 0 i).value x = (band s 0 i).difference x + (band s 0 i).value y
  unfold par at d
  rw [Row.difference,d]
  exact (Nat.sub_add_cancel k.2.le).symm

theorem leaf_value (d : Chip s x 4 2 p a) (r : valAt s 0 p = n)
    (u : valAt s 1 a = 4) (v : valAt s 2 a = 2) (w : valAt s 3 a = 1) :
    valAt s 0 x = 9 + n := by
  rw [value_add (i:=0) d.bottom, value_add (d.inner 1 (by decide) (by decide)),
    value_add (d.inner 2 (by decide) (by decide)),value_add (d.inner 3 (by decide) (by decide)),
    r,u,v,w,show valAt s 4 x = 2 from d.tip]

theorem exit_value (d : Resting s a x y z) (h : Chip s a 3 1 p c)
    (u : valAt s 0 p = 9) (v : valAt s 1 c = 2) (w : valAt s 2 c = 1) :
    valAt s 0 a = 13 ∧ valAt s 0 x = 22 ∧ valAt s 0 y = 31 ∧ valAt s 0 z = 36 := by
  have A : valAt s 3 a = 1 := h.tip
  have B : valAt s 2 a = 2 := by rw [value_add (h.inner 2 (by decide) (by decide)),w,A]
  have C : valAt s 1 a = 4 := by rw [value_add (h.inner 1 (by decide) (by decide)),v,B]
  have D : valAt s 0 a = 13 := by rw [value_add (i:=0) h.bottom,C,u]
  have e := d.first
  have f := d.second
  rw [show ht s a = 3 from h.ht] at e f
  have E : valAt s 0 x = 22 := leaf_value e D C B A
  have F : valAt s 0 y = 31 := leaf_value f E C B A
  refine ⟨D,E,F,?_⟩
  rw [value_add (i:=0) d.exit.bottom,value_add (d.exit.inner 1 (by decide) (by decide)),
    show valAt s 2 z = 1 from d.exit.tip,C,F]

#print axioms exit_value

end Seed

end OneY.WeakTR
