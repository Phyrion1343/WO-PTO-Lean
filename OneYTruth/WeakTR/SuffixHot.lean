import OneYTruth.WeakTR.SuffixHit

/-! Extraction at an internal owner is determined by the shifted local profile. The bottom parent may lie outside the suffix. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

variable (p₀ : SameTail s u a b)
include p₀

theorem SameTail.heat (d : Shape u) (w : Shape s)
    (h : Hit s 1 0 c) (k : a ≤ c) : Hit u 1 0 (c+b) := by
  have t := w.lift h
  have v := t.spine.lt
  have l : last s < s.values.length := by unfold last at *; omega
  have e := p₀.end_eq (k.trans v.le) l
  have m : last u < u.values.length := by rw [e,p₀.size];omega
  have tip : top u (last u) = 2 := by rw [e,p₀.tip (k.trans v.le) l,t.profile.2.1]
  obtain ⟨z,q⟩ := (d.tip _ m).resolve_left (by omega)
  have eq : ht u z = ht s c := by
    have r := q.tall
    rw [e,p₀.height (k.trans v.le) l,t.tall] at r
    omega
  have r : z = c+b := by
    rcases Nat.eq_zero_or_pos (ht s c) with g|g
    · have y := q.bottom.resolve_right (by rintro ⟨_,_,_,_,i⟩;omega)
      have f := t.bottom.resolve_right (by rintro ⟨_,_,_,_,i⟩;omega)
      rw [e] at y
      exact Option.some.inj (y.symm.trans ((p₀.parent (k.trans v.le) l k _).mpr f))
    have y := q.profile.2.2 _ g eq.ge
    have f := t.profile.2.2 _ g le_rfl
    rw [e] at y
    exact Option.some.inj (y.symm.trans ((p₀.parent (k.trans v.le) l k _).mpr f))
  rw [← r]
  exact q.fires

#print axioms SameTail.heat

end Seed

end OneY.WeakTR
