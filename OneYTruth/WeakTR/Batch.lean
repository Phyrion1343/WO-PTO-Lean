import OneYTruth.WeakTR.Whole

/-! Use any permitted row at a real terminal to prepare as many new heads as required. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}

/-- q 0 is the spent head. q 1 is the old terminal position. The
prefix before q 1 is unchanged, and the word can end at any later q. -/
structure Batch (s u : ZeroY.Expr) (c k N : ℕ) (q : ℕ → ℕ) : Prop where
  step : StrictDescent u s
  pos : 0 < N
  paid : anc s k c (last s)
  stays : Fixes s u (last s)
  first : q 0 = c
  one : q 1 = last s
  target : last u = q N
  order : StrictMono q
  heights : ∀ i, i ≤ N → ht u (q i) = ht s c
  heads : ∀ i, i ≤ N → top u (q i) = top s c
  route : ∀ i j r, i < j → j ≤ N → r < k → anc u r (q i) (q j)
  arrivals : ∀ x r, anc s r x (last s) → r < k → anc u r x (q 1)
  stored : ∀ x r, anc s r x c → ∀ i, i ≤ N → anc u r x (q i)

theorem batch (d : anc s k c (last s)) (v : 0 < N) :
    ∃ u q, Batch s u c k N q := by
  obtain ⟨w,p,l,a,h,t⟩ := endpoint_at (lt_last d.lt) d
  let q := fun i => column h i c
  let z := expand w N
  have e := cut_left h
  have g : StrictMono q := Cold.inc h
  have q₁ : q 1 = last s := (sew h).trans l
  have v₀ : last s ≤ q N := q₁.symm.trans_le (g.monotone v)
  have k₀ : Fixes s w (last w) := l.symm ▸ a
  have z₀ : Fixes s z (last s) :=
    combine a (frozen w N) le_rfl l.ge
  have f := cropped z (q N)
  have good (i) (u : i ≤ N) : q i < q N+1 := Nat.lt_succ_of_le (g.monotone u)
  have r := Cold.fresh h (le_refl N) e
  have m : Fixes s (crop z (q N)) (last s) :=
    combine z₀ f le_rfl (v₀.trans (Nat.le_succ _))
  refine ⟨crop z (q N),q,strict_path p (old_nonempty e) (N:=N) (path_take _ _),v,d,m,
    Cold.col_zero h _,q₁,by rw [last,crop_len r,Nat.add_sub_cancel],g,?_,?_,?_,?_,?_⟩
  · intro i u
    exact (f.height (good i u)).symm.trans
      ((Cold.profile h u e).1.trans (k₀.height e).symm)
  · intro i u
    exact (f.topValue (good i u)).symm.trans
      ((Cold.profile h u e).2.trans (k₀.topValue e).symm)
  · intro i j r b e v
    exact (keep_anc f (good j e)).mp (Cold.span h v b e)
  · intro x r j b
    apply (keep_anc f (good _ v)).mp
    have h₀ : anc w r x (last w) := by
      rw [l]
      exact (parent_ancestors le_rfl ((a.rows r).2) (t r b).symm x).mp j
    change anc z r x (column h (0+1) c)
    rw [Cold.next,← Cold.col_zero h x]
    exact (Cold.path h (Nat.zero_le N) (.inr ⟨rfl,v,b⟩)).mpr h₀
  intro x r j i u
  apply (keep_anc f (good i u)).mp
  have g₀ := Cold.link h ((keep_anc a d.lt).mp j) u e
  rw [Cold.fixed h j.lt] at g₀
  exact g₀

namespace Batch
variable {q : ℕ → ℕ} (d : Batch s u c k N q)
include d

theorem prior (v : 0 < i) : last s ≤ q i := d.one.symm.trans_le (d.order.monotone v)

theorem lt_new (l : x < last s) (v : 0 < i) : x < q i := l.trans_le (d.prior v)

theorem arrived (g : anc s r x (last s)) (l : r < k) (p : 0 < i) (v : i ≤ N) :
    anc u r x (q i) := by
  obtain e|e := (show 1 ≤ i from p).eq_or_lt
  · rw [← e]; exact d.arrivals _ _ g l
  exact (d.arrivals _ _ g l).trans (d.route _ _ _ e v l)

theorem carry : Carry s u (last s) id := carry_fixed d.stays

end Batch

#print axioms batch

end Seed

end OneY.WeakTR
