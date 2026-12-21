import OneYTruth.WeakTR.LiftPrefix

/-! An aligned prefix followed by identical columns with no positive-level edge back across the join. -/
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
theorem more (r : a ≤ s'.values.length)
    (w : n ≤ s.values.length) (e : u'.values.length = s'.values.length+b)
    (p₀ : Fixes s s' n) (q₀ : Fixes u u' (n+b))
    (add : ∀ x, n ≤ x → x < s'.values.length → (∀ z, par s' H x = some z → n ≤ z) ∧
      signatureAt u' (a+b) (x+b) = signatureAt s' a x) : Paired s' u' a b H := by
  have m (x : ℕ) (l : x < n) : marked s' u' b x ↔ marked s u b x := by
    unfold marked
    rw [← show ht s x = ht s' x from p₀.height l,
      ← show ht u (x+b) = ht u' (x+b) from q₀.height (Nat.add_lt_add_right l b)]
  have stop (x : ℕ) (t : x < s'.values.length) (u : marked s' u' b x) : x < n := by
    refine lt_of_not_ge fun g => ?_
    exact (show ht s' x < ht u' (x+b) from u).ne (congrArg Prod.fst (add _ g t).2).symm
  refine ⟨⟨⟨r,e,?_,?_,?_,?_⟩,?_⟩,d.positive,?_⟩
  · intro x l t
    rcases lt_or_ge x n with g|g
    case inr => exact congrArg (fun z => z.2.1) (add x g t).2
    exact (q₀.topValue (Nat.add_lt_add_right g b)).symm.trans ((d.tip _ l
      (g.trans_le w)).trans (p₀.topValue g))
  · intro x l t
    rcases lt_or_ge x n with g|g
    case inr => exact .inl (congrArg Prod.fst (add x g t).2)
    rw [← show ht s x = ht s' x from p₀.height g,
      ← show ht u (x+b) = ht u' (x+b) from q₀.height (Nat.add_lt_add_right g b)]
    exact d.rise _ l (g.trans_le w)
  · intro x l t i
    rcases lt_or_ge x n with g|g
    case inr =>
      have e₀ : ht u' (x+b) = ht s' x := congrArg Prod.fst (add x g t).2
      rw [levelAt,if_neg (not_lt_of_ge e₀.le)]
      exact congrArg (fun z => z.2.2 i) (add x g t).2
    have j := m x g
    unfold marked at j
    have k : levelAt s' u' b H x i = levelAt s u b H x i := by simp only [levelAt,j]
    rw [k,← show par s i x = par s' i x from ((p₀.rows _).2 _ g),
      ← show par u (levelAt s u b H x i) (x+b) = par u' (levelAt s u b H x i) (x+b) from
        ((q₀.rows _).2 _ (Nat.add_lt_add_right g b))]
    exact d.parent x l (g.trans_le w) i
  · apply propagate
    intro x y l t p
    have h : anc s' H x y := .direct p
    rcases lt_or_ge y n with g|g
    · rw [m x (h.lt.trans g),m y g]
      exact d.uniform x y l (g.trans_le w) ((keep_anc p₀ g).mpr h)
    exact iff_of_false (fun z => ((add _ g t).1 _ p).not_gt (stop x (h.lt.trans t) z))
      (fun z => g.not_gt (stop y t z))
  · intro x l t h
    have g := stop x t h
    exact ext_keep p₀ g (d.outside _ l (g.trans_le w) ((m _ g).mp h))
  intro x l t h
  have g := stop x t h
  exact ext_keep q₀ (Nat.add_lt_add_right g b) (d.hidden _ l (g.trans_le w) ((m _ g).mp h))
#print axioms more
end Paired

end Seed

end OneY.WeakTR
