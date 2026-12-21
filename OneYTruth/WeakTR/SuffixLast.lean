import OneYTruth.WeakTR.SuffixUpper

/-! A cut is internal precisely when the last positive height has its highest parent in the suffix. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def TerminalIn (s : ZeroY.Expr) (a : ℕ) :=
    ∃ i x, a ≤ x ∧ ht s (last s) = i+1 ∧ par s i (last s) = some x

theorem inside_iff (d : Ground s) (l : last s < s.values.length) :
    Inside s a ↔ TerminalIn s a := by
  constructor
  · rintro (⟨i,x,r,h⟩|⟨x,r,h⟩)
    · exact ⟨i,x,r,d.toShape.high h,h.1⟩
    have g := d.toShape.lift h
    refine ⟨_,x,r,g.tall,?_⟩
    rcases Nat.eq_zero_or_pos (ht s x) with z|z
    · rw [z]
      exact (g.anchor z).chip.bottom
    exact g.profile.2.2 _ z le_rfl
  rintro ⟨i,x,r,w,q⟩
  have v := (show anc s i x (last s) from .direct q).lt
  rcases d.toShape.classify (List.length_pos_iff.mp (by omega)) with
      t|⟨j,c,h,_⟩|⟨c,H,p,h⟩|⟨c,_,_,g,h⟩
  · have e := down (show anc s i x (last s) from .direct q) (Nat.zero_le i)
    obtain ⟨y,t'⟩ := (level (word s) 0).parent_exists 0 (last s) (floor_le e).2
    rw [show par s 0 (last s) = some y from t'] at t
    contradiction
  · have j₀ := Nat.succ.inj (w.symm.trans (d.toShape.high h))
    subst j
    have c₀ : x = c := Option.some.inj (q.symm.trans h.1)
    exact .inl ⟨_,_,r.trans_eq c₀,h⟩
  · have j₀ := Nat.succ.inj (w.symm.trans h.leaf.ht)
    subst i
    have c₀ := Option.some.inj (q.symm.trans (h.leaf.inner H h.pos (Nat.lt_succ_self _)))
    exact .inr ⟨_,r.trans_eq c₀,h.hit⟩
  have j₀ : i = 0 := Nat.succ.inj (w.symm.trans g.ht)
  subst i
  exact .inr ⟨_,r.trans_eq (Option.some.inj (q.symm.trans g.bottom)),h⟩

theorem SameTail.reverse_inside (p₀ : SameTail s u a b) (d : Ground s) (f : Ground u)
    (g : Inside u (a+b)) : Inside s a := by
  have t : a+b < last u := by
    rcases g with ⟨_,c,r,h⟩|⟨c,r,h⟩ <;> exact r.trans_lt (left_of_hit h)
  have e := p₀.size
  have v : last s < s.values.length := by unfold last at *;omega
  have m : a ≤ last s := by unfold last at *;omega
  have z := p₀.end_eq m v
  obtain ⟨i,x,r,w,q⟩ := (inside_iff f (by omega)).mp g
  rw [z,p₀.height m v] at w
  have a₀ : a ≤ x-b := by omega
  refine (inside_iff d v).mpr ⟨i,x-b,a₀,w,(p₀.parent m v a₀ i).mp ?_⟩
  rw [← z,Nat.sub_add_cancel (by omega)]
  exact q

#print axioms SameTail.reverse_inside

end Seed

end OneY.WeakTR
