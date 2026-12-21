import OneYTruth.WeakTR.Issue

/-! Returning to a stored endpoint and reviving its own issuing leaves. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem trim (l : x < last s) : StrictDescent (crop s x) s ∧
    last (crop s x) = x ∧ Fixes s (crop s x) (x+1) := by
  have e : last (crop s x) = x := by
    rw [last,crop_len (s:=s) (x:=x) (by unfold last at l; omega),Nat.add_sub_cancel]
  refine ⟨?_,e,cropped s x⟩
  obtain h|h := (path_take s (x+1)).eq_or_strictDescent
  · exact (l.ne (e.symm.trans (congrArg last h))).elim
  exact h

/-- A callback returns strictly below the current word. The internal endpoint
of this ticket was frozen and the budget is measured at the return address. -/
theorem bounce (d : Lower s k a x y z w) (r : full s w b) (l : b < last s) :
    ∃ u, StrictDescent u s ∧ last u = b ∧ Fixes s u (b+1) ∧
      Lower u k a x y z (last u) := by
  obtain ⟨t,e,j⟩ := trim l
  refine ⟨_,t,e,j,?_⟩
  rw [e]
  exact (carry_fixed j).lower (d.next r) (Nat.lt_succ_self _)

/-- Only the bottom access to the issuing leaf is needed to get back
to a private endpoint. Its program is read from the late copy. -/
structure Woken (s u : ZeroY.Expr) (a x y z w : ℕ) (f : ℕ → ℕ) : Prop where
  step : StrictDescent u s
  early : Fixes s u (last s)
  old : Ticket u a x y z w
  new : Carry s u (z+1) f
  endAt : last u = f z
  pair : Duo u a (f x) (f y)
  active : anc u 0 (f y) (last u)
  after : w < f x
  same : ∀ i, i < x → f i = i

theorem wake (d : Ticket s a x y z w) (r : anc s 0 w (last s)) :
    ∃ u f, Woken s u a x y z w f := by
  have t := d.sleep
  obtain ⟨u,f,h⟩ := split_at (t.external.trans r) (.inr rfl)
    (d.order.trans t.internal.lt).le (t.early.trans r.lt)
  have m := h.new.pair d.toDuo (t.internal.lt.trans (Nat.lt_succ_self _))
  rw [h.fixed _ d.start] at m
  refine ⟨u,f,h.descent,h.old,(carry_fixed h.old).ticket d r.lt,h.new,h.terminal,m,
    ?_,r.lt.trans_eq h.root.symm,h.fixed⟩
  rw [h.terminal]
  exact h.new.link t.internal (Nat.lt_succ_self _)

#print axioms bounce
#print axioms wake

end Seed

end OneY.WeakTR
