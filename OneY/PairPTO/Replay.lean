import OneY.PairPTO.ThresholdLimit
import OneY.PairPTO.Sentinel

/-!
A marked full-input history is enough. The last target point is reserved,
is never used by the representation, and will be renewed at a cut.
-/
namespace OneY.PairPTO
open Source

/-- The finite obligations for interpreting one source payment. The last
position z in a table of size z+1 is reserved. C uses permanent source names. -/
structure Replay (r s width : Nat) where
  holds : Stage r → Nat → Scores → (Nat → Nat) → Prop
  start : ∃ C, holds (Stage.seed r) width Scores.initial C
  bound : ∀ {A z D C x}, holds A z D C → x < A.width → C x < z
  ordered : ∀ {A z D C x y}, holds A z D C → A.Before x y → C x < C y
  rail : ∀ {A z D C x y}, holds A z D C → A.Before x y →
    Score.Full (D 0) (z+1) (C x) (C y)
  frame : ∀ {A z D C E}, holds A z D C → Scores.Valid E s (z+1) →
    (∀ i x y, y < z → E i x y = D i x y) → holds A z E C
  pay : ∀ {A z D C}, holds A z D C → Scores.Valid D s (z+1) →
    ∀ (a : Request) (ok : A.Edge a.k a.p a.c a.u),
    ∃ w E e F, Scores.Prepare s (z+1) D (w+1) E e ∧
      holds (A.fire a ok) w E F ∧ ∀ x, x < A.width → F x = e (C x)

namespace Replay
variable {r s width : Nat} (P : Replay r s width)
variable {x y : Point r} {t z : Nat} {D : Scores}

def Mark (x : Point r) (t z : Nat) (D : Scores) : Prop :=
  x.Alive t ∧ Scores.Valid D s (z+1) ∧
    ∃ C, P.holds (stage r t) z D C ∧ Score.Full (D 0) (z+1) (C x.name) z

theorem initial : P.Mark (right r) 0 width Scores.initial := by
  obtain ⟨C,h⟩ := P.start
  have hb := P.bound h (x := 1) (show 1 < 2 by decide)
  exact ⟨show 1 < 2 by decide, Scores.initial_valid _ _, C, h,
    Nat.le_of_lt hb, Nat.lt_succ_self _, rfl⟩

theorem advance (h : P.Mark x t z D) :
    ∃ w E e, Scores.Prepare s (z+1) D (w+1) E e ∧ P.Mark x (t+1) w E := by
  obtain ⟨alive,valid,C,H,rail⟩ := h
  have alive' := alive.mono (Nat.le_succ t)
  let a := schedule t
  by_cases ok : (stage r t).Edge a.k a.p a.c a.u
  · obtain ⟨w,E,e,F,p,rep,old⟩ := P.pay H valid a ok
    refine ⟨w,E,e,p,alive',p.valid valid,F,?_,?_⟩
    · rw [stage_fire (show schedule t = a from rfl) ok]
      exact rep
    · rw [old _ alive]
      have g := p.full rail
      have hl : e z = w := p.last (Nat.zero_lt_succ z)
      rw [hl] at g
      exact g
  · refine ⟨z,D,id,.refl,alive',valid,C,?_,rail⟩
    rw [stage_succ, Stage.next, dif_neg ok]
    exact H

theorem waitUntil {u : Nat} (h : P.Mark x t z D) (le : t ≤ u) :
    ∃ w E e, Scores.Prepare s (z+1) D (w+1) E e ∧ P.Mark x u w E := by
  induction le with
  | refl => exact ⟨z,D,id,.refl,h⟩
  | step _ ih =>
    obtain ⟨w,E,e,p,cur⟩ := ih
    obtain ⟨v,F,f,q,nxt⟩ := P.advance cur
    exact ⟨v,F,f ∘ e,p.trans q,nxt⟩

/-- A single genuine round, even if y was born long after the witness
stage for x. The successor representation can still mention points above y. -/
theorem descend (hs : 0 < s) (h : P.Mark x t z D) (lt : Source.lt y x) :
    ∃ u w F, Scores.Round s (z+1) D (w+1) F ∧ P.Mark y u w F := by
  obtain ⟨v,hv⟩ := y.born
  let u := max t v
  have hy : y.Alive u := Point.Alive.mono hv (Nat.le_max_right t v)
  obtain ⟨w,E,e,p,hx,vE,C,H,g⟩ := P.waitUntil h (Nat.le_max_left t v)
  have b := lt_at hy hx lt
  obtain ⟨F,q,eq,rail⟩ := vE.reset hs (P.bound H hx) (P.ordered H b) (P.rail H b) g
  have vF := q.valid vE
  exact ⟨u,w,F,p.before_round q,hy,vF,C,P.frame H vF eq,rail⟩

end Replay

namespace Source

theorem Stage.next_top {r : Nat} (A : Stage r) (a : Request)
    (hr : 1 < A.width) (ht : A.pos 1 + 1 = A.width) :
    (A.next a).pos 1 + 1 = (A.next a).width := by
  unfold Stage.next
  split
  · next h =>
    rw [A.pos_old a h hr, Price.old_of_ge (by
      have := A.slot h.2.2.1.1
      omega)]
    change _ = A.width + (A.pos a.u - A.pos a.c)
    omega
  · exact ht

theorem right_top {r : Nat} (x : Point r) : x = right r ∨ Source.lt x (right r) := by
  obtain ⟨t,hx⟩ := x.born
  have alive : ∀ u, 1 < (stage r u).width :=
    fun u => Nat.lt_of_lt_of_le (show 1 < (stage r 0).width from Nat.lt_succ_self 1)
      (width_mono (Nat.zero_le u))
  have top : ∀ u, (stage r u).pos 1 + 1 = (stage r u).width := by
    intro u
    induction u with
    | zero => rfl
    | succ u ih => rw [stage_succ]; exact Stage.next_top _ _ (alive _) ih
  have h := (stage r t).slot hx
  have hh := top t
  by_cases e : (stage r t).pos x.name = (stage r t).pos 1
  · exact .inl (Point.ext ((stage r t).unique hx (alive t) e))
  · exact .inr ⟨t,hx,alive t,show (stage r t).pos x.name < (stage r t).pos 1 by omega⟩

end Source
end OneY.PairPTO
