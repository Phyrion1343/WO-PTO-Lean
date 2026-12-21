import OneYTruth.WeakTR.LiftHeat

/-! Stability of alignment on a common retained prefix. -/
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

variable {s' u' : ZeroY.Expr}
omit d in
theorem ext_keep (q : Fixes s s' n) (l : x < n) (f : ExternalBelow s a H x) :
    ExternalBelow s' a H x := by
  have q' : Fixes s' s n := ⟨fun _ g => (q.1 _ g).symm,fun _ g => (q.2 _ g).symm⟩
  exact fun i z j o => f i z j (o.restricted q' l)
theorem take (v : s'.values.length ≤ n) (r : a ≤ s'.values.length)
    (w : n ≤ s.values.length) (e : u'.values.length = s'.values.length+b)
    (p₀ : Fixes s s' n) (q₀ : Fixes u u' (n+b)) : Paired s' u' a b H := by
  have m (x : ℕ) (l : x < n) : marked s' u' b x ↔ marked s u b x := by
    unfold marked
    rw [← show ht s x = ht s' x from p₀.height l,
      ← show ht u (x+b) = ht u' (x+b) from q₀.height (Nat.add_lt_add_right l b)]
  refine ⟨⟨⟨r,e,?_,?_,?_,?_⟩,?_⟩,d.positive,?_⟩
  · intro x l t
    have g := t.trans_le v
    exact (q₀.topValue (Nat.add_lt_add_right g b)).symm.trans ((d.tip _ l
      (g.trans_le w)).trans (p₀.topValue g))
  · intro x l t
    have g := t.trans_le v
    rw [← show ht s x = ht s' x from p₀.height g,
      ← show ht u (x+b) = ht u' (x+b) from q₀.height (Nat.add_lt_add_right g b)]
    exact d.rise _ l (g.trans_le w)
  · intro x l t i
    have g := t.trans_le v
    have j := m x g
    unfold marked at j
    have k : levelAt s' u' b H x i = levelAt s u b H x i := by simp only [levelAt,j]
    rw [k,← show par s i x = par s' i x from ((p₀.rows _).2 _ g),
      ← show par u (levelAt s u b H x i) (x+b) = par u' (levelAt s u b H x i) (x+b) from
        ((q₀.rows _).2 _ (Nat.add_lt_add_right g b))]
    exact d.parent x l (g.trans_le w) i
  · intro x y l t p
    have g := t.trans_le v
    rw [m x (p.lt.trans g),m y g]
    exact d.uniform x y l (g.trans_le w) ((keep_anc p₀ g).mpr p)
  · intro x l t h
    have g := t.trans_le v
    exact ext_keep p₀ g (d.outside _ l (g.trans_le w) ((m _ g).mp h))
  intro x l t h
  have g := t.trans_le v
  exact ext_keep q₀ (Nat.add_lt_add_right g b) (d.hidden _ l (g.trans_le w) ((m _ g).mp h))
#print axioms take
end Paired

end Seed

end OneY.WeakTR
