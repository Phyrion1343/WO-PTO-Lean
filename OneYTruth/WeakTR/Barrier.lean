import OneYTruth.WeakTR.Collateral

/-! A protected interval cannot be cut in the middle, even in the prefix of a dormant program. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry}

/-- A sleeping record starts with a live leaf f and the next column g.
The internal endpoint x belongs to g's bottom branch, the user y does not. -/
structure Sleep (s : ZeroY.Expr) (f g x y : ℕ) : Prop where
  follow : f < g
  leg : par s 0 g = some f
  internal : anc s 0 g x
  early : x < y
  external : anc s 0 f y
  missed : ¬anc s 0 g y

variable {f g : ℕ}

theorem Sleep.interval (d : Sleep s f g x y) (k : anc s 0 c y) (l : f < c) :
    x < c := by
  rcases lt_trichotomy c g with t|rfl|t
  · exact (no_through d.leg l (between k t (d.internal.lt.trans d.early))).elim
  · exact (d.missed k).elim
  by_contra! a
  obtain rfl|e := a.eq_or_lt
  · exact d.missed (d.internal.trans k)
  exact d.missed ((between d.internal t e).trans k)

theorem Sleep.separate (d : Sleep s f g x y) (k : anc s 0 c z) (v : y ≤ z) :
    c ≤ f ∨ x < c := by
  rw [or_iff_not_imp_left]
  intro e
  by_cases l : c < y
  · apply d.interval _ (lt_of_not_ge e)
    obtain rfl|t := v.eq_or_lt
    · exact k
    exact between k l t
  exact d.early.trans_le (le_of_not_gt l)

theorem Sleep.earlier (d : Sleep s f g x y) (k : anc s 0 c y) (l : f < c) :
    Sleep s f g x c :=
  ⟨d.follow,d.leg,d.internal,d.interval k l,common_at d.external k l le_rfl,
    fun w => d.missed (w.trans k)⟩

theorem Usable.sleep (w : Usable s e y) : Sleep s e.f e.g e.d y :=
  ⟨Nat.lt_succ_self _,w.second.bottom,.step (.direct w.third) w.fourth.bottom,
    w.later,w.access,w.skipped⟩

theorem Usable.charge (w : Usable s e y) : anc s 13 e.z y :=
  w.link.trans (down (extend w.main w.reach) w.high.le)

theorem Usable.before (w : Usable s e y) (k : anc s j c y)
    (p : ht s e.T < j) (l : c ≠ e.f) : Usable s e c := by
  have r := full_before w.reach k p
  have f : e.f < c := by
    rcases lt_trichotomy c e.f with a|a|a
    · have b := common_at (down k (Nat.zero_le _)) w.access a le_rfl
      exact (no_through w.first.bottom r.lt b).elim
    · exact (l a).elim
    exact a
  have d := w.sleep.earlier (down k (Nat.zero_le _)) f
  exact ⟨w.toPanel,r,d.external,d.missed,d.early⟩

theorem Usable.transfer (w : Usable s e x) (l : anc s j x y) (p : ht s e.T ≤ j) :
    Usable s e y := by
  have b := down l (Nat.zero_le _)
  exact ⟨w.toPanel,w.reach.trans (down l p),w.access.trans b,
    avoid b (w.sleep.internal.lt.trans w.later) w.skipped,w.later.trans l.lt⟩

#print axioms Sleep.separate
#print axioms Usable.before

end Seed

end OneY.WeakTR
