import OneYTruth.WeakTR.Theta
import OneYTruth.WeakTR.Transport

/-! Uniform packet geometry in all genuine approximants of the proposed word. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

abbrev slot (b c : ℕ) := column theta_hit b c
abbrev f (b : ℕ) := slot b 8
abbrev g (b : ℕ) := slot b 9
abbrev t (b : ℕ) := slot b 10
abbrev F (m : ℕ) := expand theta m

theorem f_eq (b) : f b = 8+b*3 := rfl
theorem g_eq (b) : g b = 9+b*3 := rfl
theorem t_eq (b) : t b = 10+b*3 := rfl

structure Chip (s : ZeroY.Expr) (x h z lo sponsor : ℕ) : Prop where
  ht : height (word s).row x = h
  tip : (band s 0 h).value x = z
  bottom : (band s 0 0).forest.parent x = some lo
  inner : ∀ r, 0 < r → r < h → (band s 0 r).forest.parent x = some sponsor

variable {m b c h z lo q : ℕ}
theorem chip_copy (a : b ≤ m) (u : c < 11) (e : Chip theta c h z lo q) :
    Chip (F m) (slot b c) h z (slot b lo) (slot b q) := by
  have v (r : ℕ) := column_rows theta_hit a (c:=c) u 0 r (fun _ => Nat.zero_le _)
  refine ⟨(column_height theta_hit a (c:=c) u).trans e.ht,
    (v h).1.trans e.tip, (v 0).2.trans ?_,fun r l j => (v r).2.trans ?_⟩
  · rw [e.bottom]; rfl
  rw [e.inner _ l j]; rfl

theorem first : Chip theta 8 3 2 7 7 := by
  refine ⟨rfl,rfl,rfl,fun r l j => ?_⟩
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl <;> rfl

theorem second : Chip theta 9 3 2 8 7 := by
  refine ⟨rfl,rfl,rfl,fun r l j => ?_⟩
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl <;> rfl

theorem tail : Chip theta 10 2 1 9 7 := by
  refine ⟨rfl,rfl,rfl,fun r l j => ?_⟩
  obtain rfl := (show r = 1 by omega)
  rfl

theorem root : Chip theta 7 2 1 3 3 := by
  refine ⟨rfl,rfl,rfl,fun r l j => ?_⟩
  obtain rfl := (show r = 1 by omega)
  rfl

theorem packets (a : b ≤ m) :
    Chip (F m) 7 2 1 3 3 ∧
    Chip (F m) (f b) 3 2 7 7 ∧
    Chip (F m) (g b) 3 2 (f b) 7 ∧
    Chip (F m) (t b) 2 1 (g b) 7 :=
  ⟨chip_copy a (by decide) root,chip_copy a (by decide) first,
    chip_copy a (by decide) second,chip_copy a (by decide) tail⟩

theorem last_eq (m) : (F m).values.length-1 = t m := by
  rw [theta_width,t_eq]
  omega

theorem pay (m) : Hit (F m) 0 1 7 := by
  rw [Hit,last_eq]
  refine ⟨(packets (le_refl m)).2.2.2.inner 1 (by decide) (by decide),?_⟩
  have l := (column_rows theta_hit (le_refl m) (c:=10) (by decide) 0 1
    (fun _ => Nat.zero_le _)).1
  have r := (column_rows theta_hit (le_refl m) (c:=7) (by decide) 0 1
    (fun _ => Nat.zero_le _)).1
  exact l.trans ((congrArg (·+1) r).symm)

#print axioms packets
#print axioms pay

end Seed

end OneY.WeakTR
