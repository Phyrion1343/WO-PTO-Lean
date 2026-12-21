import OneYTruth.WeakTR.SuffixCold

/-! Internal ancestry and lifted regions depend only on the suffix signature. -/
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

theorem SameTail.anc_iff (r : a ≤ x) (v : y < s.values.length) (i : ℕ) :
    anc u i (x+b) (y+b) ↔ anc s i x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    constructor
    · intro h
      have t := h.lt
      have l : a ≤ y := by omega
      cases h with
      | direct q => exact .direct ((p₀.parent l v r _).mp q)
      | @step z _ g q =>
        have e := g.lt
        have m : z < y+b := (show anc u i z (y+b) from .direct q).lt
        have u₀ : z-b+b = z := by omega
        have d := (p₀.parent l v (show a ≤ z-b by omega) i).mp (by rw [u₀]; exact q)
        exact .step ((ih (z-b) (by omega) (by omega)).mp (by rw [u₀];exact g)) d
    intro h
    have l := r.trans h.lt.le
    cases h with
    | direct q => exact .direct ((p₀.parent l v r _).mpr q)
    | @step z _ g q =>
      have m : z < y := (show anc s i z y from .direct q).lt
      exact .step ((ih _ m (m.trans v)).mpr g) ((p₀.parent l v (r.trans g.lt.le) _).mpr q)

theorem SameTail.cone (h : Hot s c H p) (q : Hot u (c+b) H k)
    (l : a ≤ c) (v : y < s.values.length) :
    q.ctx.InCone (y+b) ↔ h.ctx.InCone y := by
  have t := h.lt
  have e : c < s.values.length := by unfold last at *;omega
  rw [q.cone_iff,h.cone_iff,Nat.add_left_inj]
  change _ ∨ anc u (ht u (c+b)) (c+b) (y+b) ↔ _ ∨ anc s (ht s c) c y
  rw [p₀.height l e,p₀.anc_iff l v]

#print axioms SameTail.cone

end Seed

end OneY.WeakTR
