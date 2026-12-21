import OneYTruth.WeakTR.Split

/-! Certificates for an issuing pair, stored continuation and sleeping ticket. No upper leg to the stored endpoint is required. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}

variable {t v : ZeroY.Expr} {l o w : ℕ}

/-- The pair belongs to a particular stored program. -/
structure Duo (s : ZeroY.Expr) (a x y : ℕ) : Prop where
  high : 0 < ht s a
  head : top s a = 1
  first : Chip s x (ht s a+1) 2 a a
  second : Chip s y (ht s a+1) 2 x a

structure Ticket (s : ZeroY.Expr) (a x y z w : ℕ) : Prop extends Duo s a x y where
  sleep : Sleep s x y z w
  reach : full s a w

def Lower (s : ZeroY.Expr) (k a x y z w : ℕ) :=
  Ticket s a x y z w ∧ ht s a+k ≤ ht s w

theorem Duo.start (d : Duo s a x y) : a < x :=
  (band s 0 0).forest.parent_left d.first.bottom

theorem Duo.order (d : Duo s a x y) : x < y :=
  (band s 0 0).forest.parent_left d.second.bottom

theorem Panel.duo (d : Panel s e) : Duo s e.T e.f e.g :=
  ⟨Nat.zero_lt_of_lt (d.high.trans (full_lt d.main)),d.topT,d.first,d.second⟩

theorem Usable.ticket (d : Usable s e w) : Ticket s e.T e.f e.g e.d w :=
  ⟨d.duo,d.sleep,d.reach⟩

theorem Carry.pair (h : Carry s u n f) (d : Duo s a x y) (p : y < n) :
    Duo u (f a) (f x) (f y) := by
  have t := d.order.trans p
  have v := d.start.trans t
  exact ⟨d.high.trans_le (h.taller v),(h.tip v).trans d.head,
    h.leaf d.first d.high t,h.leaf d.second d.high p⟩

theorem Carry.ticket (h : Carry s u n f) (d : Ticket s a x y z w) (p : w < n) :
    Ticket u (f a) (f x) (f y) (f z) (f w) := by
  have l := d.sleep.early.trans p
  have t := h.pair d.toDuo (d.sleep.internal.lt.trans l)
  exact ⟨t,⟨t.order,t.second.bottom,h.link d.sleep.internal l,h.mono d.sleep.early,
    h.link d.sleep.external p,mt (h.bottom p).mp d.sleep.missed⟩,h.allRows d.reach p⟩

theorem Carry.lower (h : Carry s u n f) (d : Lower s k a x y z w) (p : w < n) :
    Lower u k (f a) (f x) (f y) (f z) (f w) :=
  ⟨h.ticket d.1 p,h.room d.1.reach d.2 p⟩

theorem Ticket.advance (d : Ticket s a x y z w) (r : anc s j w o) (p : ht s a ≤ j) :
    Ticket s a x y z o := by
  have b := down r (Nat.zero_le _)
  have t := d.sleep
  exact ⟨d.toDuo,⟨t.follow,t.leg,t.internal,t.early.trans r.lt,t.external.trans b,
    avoid b (t.internal.lt.trans t.early) t.missed⟩,d.reach.trans (down r p)⟩

theorem Ticket.before (d : Ticket s a x y z w) (r : anc s j c w) (p : ht s a < j)
    (t : top s c = 1) : Ticket s a x y z c := by
  have q := full_before d.reach r p
  have b := down r (Nat.zero_le _)
  have m : x < c := by
    rcases lt_trichotomy c x with l|rfl|l
    · exact (no_through d.first.bottom q.lt (common_at b d.sleep.external l le_rfl)).elim
    · exact ((by decide : (2 : ℕ) ≠ 1) (d.first.top.symm.trans t)).elim
    exact l
  exact ⟨d.toDuo,d.sleep.earlier b m,q⟩

theorem Lower.next (d : Lower s k a x y z w) (h : full s w o) : Lower s k a x y z o :=
  ⟨d.1.advance h (full_lt d.1.reach).le,d.2.trans (full_lt h).le⟩

#print axioms Carry.lower
#print axioms Ticket.before

end Seed

end OneY.WeakTR
