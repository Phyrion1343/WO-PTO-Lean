import OneYTruth.WeakTR.Launch

/-! Restoring the closed initial segment of a saved computation when its head is called. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

/-- No claim is made on the unused tail of this function. -/
def redirect (x y i : ℕ) := if i < x then i else y+(i-x)

theorem redirect_mono (l : x ≤ y) : StrictMono (redirect x y) := by
  intro a b k
  unfold redirect
  split <;> split <;> omega

@[simp] theorem redirect_self (x y : ℕ) : redirect x y x = y := by simp [redirect]

theorem redirect_before (l : i < x) : redirect x y i = i := if_pos l

/-- We only call heads with top 1. At the new terminal all the
frozen incoming legs are still usable, including expensive ones. -/
theorem redirect_carry (m : Fixes s u (x+1)) (l : x < y)
    (t : top s x = 1) (p : top u y = 1) (d : ht u y = ht s x)
    (new : anc u 0 x y)
    (old : ∀ i j, anc s i j x → anc u i j y) :
    Carry s u (x+1) (redirect x y) := by
  let f := redirect x y
  have h : ∀ i, i < x → f i = i := fun i g => redirect_before g
  have hx : f x = y := redirect_self _ _
  have ht₀ (i) (k : i < x+1) : ht u (f i) = ht s i := by
    obtain rfl|w := (Nat.le_of_lt_succ k).eq_or_lt
    · rw [hx]; exact d
    rw [h i w]; exact (m.height k).symm
  have leg {i a b} (e : anc s i a b) (k : b < x+1) : anc u i (f a) (f b) := by
    rw [h a (e.lt.trans_le (Nat.le_of_lt_succ k))]
    obtain rfl|w := (Nat.le_of_lt_succ k).eq_or_lt
    · rw [hx]; exact old _ _ e
    rw [h _ w]; exact (keep_anc m k).mp e
  change Carry s u _ f
  refine ⟨redirect_mono l.le,fun k => (ht₀ _ k).ge,?_,?_,leg,?_,?_,?_,?_,?_⟩
  · intro i k
    obtain rfl|w := (Nat.le_of_lt_succ k).eq_or_lt
    · rw [hx,p,t]
    rw [h i w]; exact (m.topValue k).symm
  · intro i j k
    refine ⟨fun e => ?_,fun e => leg e k⟩
    have ij := (show StrictMono f from redirect_mono l.le).lt_iff_lt.mp e.lt
    have ix := ij.trans_le (Nat.le_of_lt_succ k)
    rw [h _ ix] at e
    obtain rfl|w := (Nat.le_of_lt_succ k).eq_or_lt
    · rw [hx] at e
      exact (keep_anc m k).mpr (common_at e new ix le_rfl)
    rw [h _ w] at e; exact (keep_anc m k).mpr e
  · intro i j r k
    unfold full; rw [ht₀ i (r.lt.trans k)]
    exact leg r k
  · intro i j r a b k
    rw [ht₀ i (a.lt.trans k),ht₀ j k]; exact b
  · intro i j z r a b k
    rw [ht₀ z (a.lt.trans (b.lt.trans k))]; exact leg b k
  · intro i j z a b k
    have v := (a.above rfl b).lt
    have g := (band s 0 0).forest.parent_left a.bottom
    have e : i < x := lt_of_le_of_ne (Nat.le_of_lt_succ k) fun eq =>
      (by decide : (2 : ℕ) ≠ 1) (a.top.symm.trans ((congrArg (top s) eq).trans t))
    rw [h _ e,h _ (v.trans e),h _ (g.trans e),← show ht s j = ht u j from m.height (v.trans k)]
    exact a.keep m k
  intro E i a k
  have v := a.later.trans_le (Nat.le_of_lt_succ k)
  rw [Entry.map,h _ (a.link.lt.trans (a.main.lt.trans (a.gap.trans
    (a.sleep.follow.trans (a.sleep.internal.lt.trans v))))),h _ (a.main.lt.trans
    (a.gap.trans (a.sleep.follow.trans (a.sleep.internal.lt.trans v)))),
    h _ (a.gap.trans (a.sleep.follow.trans (a.sleep.internal.lt.trans v))),
    h _ (a.sleep.follow.trans (a.sleep.internal.lt.trans v)),h _ (a.sleep.internal.lt.trans v),
    h _ (a.work.lt.trans v),h _ v]
  exact ⟨rfl,rfl,rfl,(m.2 _ (a.work.lt.trans (a.later.trans k))).symm.trans a.third⟩

#print axioms redirect_carry

end Seed

end OneY.WeakTR
