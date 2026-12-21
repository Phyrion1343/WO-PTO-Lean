import OneYTruth.WeakTR.Price

/-! Chains of real heads. Saving a continuation consumes one link and preserves earlier links. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

variable {p q : Price} {w : ℕ → ℕ}

theorem Price.At.lift (h : p.At s x) (k : Fixes s u n) (l : x < n) : p.At u x :=
  Price.modify (s:=s) h fun _ v _ => keep_full k l v

theorem Price.Owes.arrival (h : p.Owes s x (last s)) (k₀ : p.cost s < k)
    (m : Batch s u a k N w) (v : 0 < i) (l : i ≤ N) : p.Owes u x (w i) := by
  refine ⟨h.1.lift m.stays h.lt,?_⟩
  rw [← h.1.agree m.stays h.lt.le]
  exact m.arrived h.2 k₀ v l

theorem Price.Owes.call (h : p.Owes s x (last s)) (k₀ : p.cost s < k)
    (m : Door s u a k) : p.Owes u x (last u) := by
  refine ⟨h.1.lift m.same h.lt,?_⟩
  rw [← h.1.agree m.same h.lt.le]
  exact m.link h.2 k₀

theorem Price.Owes.back (h : p.Owes s x a) (m : Batch s u a k N w) (l : i ≤ N) :
    p.Owes u x (w i) := by
  have d := h.lt.trans m.paid.lt
  refine ⟨h.1.lift m.stays d,?_⟩
  rw [← h.1.agree m.stays d.le]
  exact m.stored _ _ h.2 i l

def Line (s : ZeroY.Expr) (p : Price) : ℕ → ℕ → Prop
  | 0,_ => True
  | n+1,y => ∃ x, top s x = 1 ∧ p.Owes s x y ∧ Line s p n x

theorem Line.less (h : Line s p n y) (l : i ≤ n) : Line s p i y := by
  induction i generalizing n y with
  | zero => trivial
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨x,t,b,c⟩ := h
      exact ⟨x,t,b,ih c (Nat.le_of_succ_le_succ l)⟩

theorem Line.move (h : Line s p i y) (m : Carry s u n f) (l : y < n) :
    Line u (p.map f) i (f y) := by
  induction i generalizing y with
  | zero => trivial
  | succ i ih =>
    obtain ⟨x,a,b,c⟩ := h
    exact ⟨_,(m.tip (b.lt.trans l)).trans a,b.rename m l,ih c (b.lt.trans l)⟩

theorem Line.keep (h : Line s p i y) (m : Fixes s u n) (l : y < n) : Line u p i y := by
  simpa only [Price.ident,id_eq] using h.move (carry_fixed m) l

theorem Line.back (h : Line s p i a) (m : Batch s u a k N w) (l : j ≤ N) :
    Line u p i (w j) := by
  cases i with
  | zero => trivial
  | succ i =>
    obtain ⟨x,t,b,c⟩ := h
    have d := b.lt.trans m.paid.lt
    exact ⟨x,(m.stays.topValue d).symm.trans t,b.back m l,c.keep m.stays d⟩

theorem Line.renew (m : Batch s u a k N w) (t : top s a = 1) (d : p.At s a)
    (k₀ : p.cost s < k) (l : i ≤ N) : Line u p i (w i) := by
  have b : p.At u a := d.lift m.stays m.paid.lt
  have r := k₀
  rw [d.agree m.stays m.paid.lt.le] at r
  have h (j) (v : j ≤ N) : p.At u (w j) := by
    cases j with
    | zero => rwa [m.first]
    | succ j =>
      have z := m.route 0 (j+1) (p.cost u) (Nat.succ_pos _) v r
      rw [m.first] at z
      exact b.extend z le_rfl
  induction i with
  | zero => trivial
  | succ i ih =>
    have g := Nat.le_of_succ_le l
    exact ⟨_,(m.heads i g).trans t,⟨h _ g,m.route _ _ _ (Nat.lt_succ_self _) l r⟩,ih g⟩

#print axioms Line.move
#print axioms Line.renew

end Run

end OneY.WeakTR
