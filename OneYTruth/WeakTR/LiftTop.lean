import OneYTruth.WeakTR.LiftFlat

/-! Transport of the topmost positive edge outside the inserted row. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Paired
variable (d : Paired s u a b H)
include d

theorem roll (l : a ≤ x) (v : x < s.values.length) (g : ht s x = k+1)
    (p : marked s u b x → ht s x ≠ H) :
    ht u (x+b) = levelAt s u b H x k + 1 := by
  rw [d.height l v,g]
  by_cases r : marked s u b x
  · have w := (d.bounds l v r).1
    have e := p r
    unfold marked at r
    rw [levelAt,if_pos r,levelAt,if_pos r]
    unfold skipRow
    split_ifs <;> omega
  unfold marked at r
  rw [levelAt,if_neg r,levelAt,if_neg r]

theorem back (l : a ≤ y) (v : y < s.values.length) (z : a ≤ x)
    (w : ht u (y+b) = j+1) (q : par u j (y+b) = some (x+b))
    (g : marked s u b y → ht s y ≠ H) :
    ∃ i, ht s y = i+1 ∧ par s i y = some x ∧ j = levelAt s u b H x i := by
  have t := d.positive
  have r : 0 < ht s y := by rcases d.rise y l v with h|h <;> omega
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero r.ne'
  have f := Nat.succ.inj (w.symm.trans (d.roll l v e g))
  have c := (d.leg z l v i).mp (by rw [← f];exact q)
  exact ⟨i,e,c,f.trans (d.owner z v (show anc s i x y from .direct c) le_rfl).symm⟩

theorem read_heat (l : a ≤ c) (e : last s < s.values.length) (f : Ground u)
    (q : Hit u 1 0 (c+b)) : marked s u b (last s) → ht s (last s) ≠ H := by
  have t := f.toShape.lift q
  have k := d.end_eq e
  have m := t.spine
  have p := t.tall
  rw [k] at m p
  intro g
  have w := d.inverse_height l (by have := m.lt;omega) e m g
  have := d.bounds (show a ≤ last s by have := m.lt;omega) e g
  omega
#print axioms back
#print axioms read_heat
end Paired

end Seed

end OneY.WeakTR
