import OneYTruth.WeakTR.RestingHeat

/-! All earlier triples in every lifted copy of the first hot prefix, with numerical column addresses. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

abbrev front (m : ℕ) := crop (F m) (Seed.g m)
abbrev jump (m b : ℕ) := b * (2+m*3)

theorem front_last (m : ℕ) : last (front m) = Seed.g m := by
  have l : Seed.g m < (F m).values.length := by rw [theta_width,g_eq]; omega
  rw [last,crop_len l,Nat.add_sub_cancel]

theorem front_hot (m : ℕ) : Hot (front m) 7 2 (Seed.f m) := by
  obtain ⟨d,_,u,_⟩ := packets (le_refl m)
  have q := cropped (F m) (Seed.g m)
  have a := d.keep q (by rw [g_eq]; omega)
  exact ⟨by decide,a.ht,a.top,by rw [front_last]; exact u.keep q (Nat.lt_succ_self _)⟩

theorem front_shift (m b : ℕ) (v : 7 ≤ x) :
    (front_hot m).atCol b x = x + jump m b := by
  rw [(front_hot m).shift b v,front_last,g_eq,jump,show 9 + m * 3 - 7 = 2 + m * 3 by omega]

theorem lifted_earlier (p : i < m) (q : b ≤ N) :
    let w := expand (front m) N
    Resting w (7+jump m b) (Seed.f i+jump m b) (Seed.g i+jump m b) (Seed.t i+jump m b) ∧
    ht w (7+jump m b) = 2+b ∧
    Hit (crop w (Seed.t i+jump m b)) 0 1 (7+jump m b) := by
  have r : Seed.t i < Seed.g m := by rw [t_eq,g_eq]; omega
  have d := (resting p.le).keep (cropped _ (Seed.g m)) (Nat.lt_succ_of_lt r)
  have h := d.owner (front_hot m) q (by rw [front_last]; exact r)
  rw [front_shift m b le_rfl,front_shift m b (show 7 ≤ Seed.f i by rw [f_eq]; omega),
    front_shift m b (show 7 ≤ Seed.g i by rw [g_eq]; omega),
    front_shift m b (show 7 ≤ Seed.t i by rw [t_eq]; omega)] at h
  exact h

theorem shifted_charge :
    Hit (crop (expand (front 1) 1) 15) 0 1 12 :=
  (lifted_earlier (i:=0) (m:=1) (b:=1) (N:=1) (by decide) le_rfl).2.2

#print axioms lifted_earlier
#print axioms shifted_charge

end Seed

end OneY.WeakTR
