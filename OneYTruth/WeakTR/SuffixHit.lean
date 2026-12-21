import OneYTruth.WeakTR.SuffixRelation

/-! The last column determines the same internal cut in either suffix. Only an external bottom exit may require a separate rule. -/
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

theorem SameTail.end_eq (_l : a ≤ last s) (v : last s < s.values.length) :
    last u = last s+b := by
  have := p₀.size
  unfold last at *
  omega

theorem SameTail.cold (d : Shape u) (k₀ : Hit s 0 k c) (w : Shape s)
    (v : a ≤ c) : Hit u 0 k (c+b) := by
  have t := cut_left k₀
  have l : last s < s.values.length := by unfold last at *;omega
  have e := p₀.end_eq (v.trans t.le) l
  have h : ht u (last u) = k+1 := e.symm ▸
    ((p₀.height (v.trans t.le) l).trans (w.high k₀))
  have z : top u (last u) = 1 := e.symm ▸
    ((p₀.tip (v.trans t.le) l).trans (budget_terminal k₀ w))
  have q : par u k (last u) = some (c+b) := by
    rw [e,p₀.parent (v.trans t.le) l v]
    exact k₀.1
  have r : u.values ≠ [] := by
    intro r
    have := p₀.size
    rw [r,List.length_nil] at this
    omega
  rcases d.classify r with g|⟨j,x,f,_⟩|⟨x,H,y,f⟩|⟨x,_,_,f,_⟩
  · have y := down (show anc u k (c+b) (last u) from .direct q) (Nat.zero_le k)
    obtain ⟨j,t⟩ := (level (word u) 0).parent_exists 0 (last u) (floor_le y).2
    exact (by rw [show par u 0 (last u) = some j from t] at g;contradiction)
  · have t := d.high f
    have h₁ : j = k := by omega
    subst j
    have h₂ := Option.some.inj (q.symm.trans (show par u k (last u) = some x from f.1))
    rw [h₂]
    exact f
  · exact ((by decide : (2:ℕ) ≠ 1) (f.leaf.top.symm.trans z)).elim
  exact ((by decide : (2:ℕ) ≠ 1) (f.top.symm.trans z)).elim

#print axioms SameTail.cold

end Seed

end OneY.WeakTR
