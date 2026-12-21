import OneYTruth.WeakTR.HeatValues

/-! Exact values for every earlier surviving triple after one lift, independently of the number of later copies. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem first_lift_values (p : i < m) (q : 1 ≤ N) :
    let w := expand (front m) N
    valAt w 0 (7 + jump m 1) = 13 ∧ valAt w 0 (Seed.f i + jump m 1) = 22 ∧
    valAt w 0 (Seed.g i + jump m 1) = 31 ∧ valAt w 0 (Seed.t i + jump m 1) = 36 := by
  have k := (front_hot m).seam (b:=0) q
  rw [front_shift m 1 le_rfl, front_shift m 0 le_rfl,
    front_shift m 0 (show 7 ≤ Seed.f m by rw [f_eq]; omega)] at k
  simp only [jump,zero_mul,Nat.add_zero] at k
  have U := combine (cropped (F m) (Seed.g m)) (frozen (front m) N)
    (i:=Seed.g m) (Nat.le_succ _) (front_last m).ge
  have V (x r) (l : x < Seed.g m) : valAt (expand (front m) N) r x = valAt (F m) r x :=
    ((U.rows r).1 _ l).symm
  have t : 7 < Seed.g m := by rw [g_eq]; omega
  refine exit_value (lifted_earlier p q).1 k ?_ ?_ ?_
  · rw [V _ _ (show Seed.f m < Seed.g m by rw [f_eq,g_eq]; omega)]
    exact (column_rows theta_hit (le_refl m) (c:=8) (by decide) 0 0 (fun _ => le_rfl)).1
  · rw [V _ _ t]
    exact (column_rows theta_hit (le_refl m) (c:=7) (by decide) 0 1 (fun _ => Nat.zero_le _)).1
  rw [V _ _ t]
  exact (packets (le_refl m)).1.tip

theorem payment_36_to_13 :
    let w := expand (front 1) 1
    valAt w 0 15 = 36 ∧ valAt w 0 12 = 13 ∧ par w 1 15 = some 12 ∧
      Hit (crop w 15) 0 1 12 := by
  have d := first_lift_values (i:=0) (m:=1) (N:=1) (by decide) le_rfl
  have r := lifted_earlier (i:=0) (m:=1) (b:=1) (N:=1) (by decide) le_rfl
  exact ⟨d.2.2.2,d.1,r.1.pays.1,shifted_charge⟩

#print axioms first_lift_values
#print axioms payment_36_to_13

end Seed

end OneY.WeakTR
