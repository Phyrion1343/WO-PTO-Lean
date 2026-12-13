import OneYTruth.ACA.SecondRenaming
import OneYTruth.ACA.Henkin

/-! Maximal propositional theories with witnesses for both sorts. A
condition is a single formula consistent with the global hypotheses.
The generic filter decides each formula and supplies fresh eigenvariables.
No inference rule has infinitely many premises. -/
namespace OneY.PairPTO.ACA.Second
open Function Calibration Formula

structure Theory where
  base : Set Formula
  wo : Nat.Partrec.Code → Formula
  extra : Set Formula

namespace Theory
variable {T : Theory} {p q r : Formula}
def proves (T : Theory) := Derives (calculus T.base T.wo) T.extra

def holds (v : Formula → Bool) (p : Formula) := p.boolEval v = true

@[simp] theorem holds_neg {v p} : holds v (.neg p) ↔ ¬holds v p := by
  simp [holds, boolEval]
@[simp] theorem holds_and {v p q} : holds v (.and p q) ↔ holds v p ∧ holds v q := by
  simp [holds, boolEval]
@[simp] theorem holds_imp {v p q} : holds v (.imp p q) ↔ (holds v p → holds v q) := by
  simp [imp, not_and]

theorem logic (l : Logical p) : T.proves p :=
  .rule (n := 0) (p := Fin.elim0) (Rule.logical l) (fun i => i.elim0)

theorem tautology (h : ∀ v, holds v p) : T.proves p :=
  logic (.taut ((taut_iff p).mpr h))

theorem mp (h : T.proves p) (k : T.proves (.imp p q)) : T.proves q :=
  .rule (n := 2) (p := fun i => if i.val = 0 then p else p.imp q)
    (Rule.mp rfl) (fun i => by split; exact h; exact k)

theorem prop1 (h : T.proves p) (k : ∀ v, holds v p → holds v q) : T.proves q :=
  mp h (tautology fun v => holds_imp.mpr (k v))

theorem prop2 (h : T.proves p) (g : T.proves q)
    (k : ∀ v, holds v p → holds v q → holds v r) : T.proves r :=
  mp g (prop1 h fun v hv => holds_imp.mpr (k v hv))

theorem gen (h : T.proves p) (x : Nat) : T.proves (.all x p) :=
  .rule (n := 1) (p := fun _ => p) (Rule.gen x) (fun _ => h)

theorem genSet (h : T.proves p) (x : Nat) : T.proves (.allSet x p) :=
  .rule (n := 1) (p := fun _ => p) (Rule.genSet x) (fun _ => h)

theorem elim (h : T.proves (.imp p q)) {x : Nat} (a : ¬q.free false x) :
    T.proves (.imp (.ex x p) q) :=
  .rule (n := 1) (p := fun _ => p.imp q) (Rule.elim rfl a) (fun _ => h)

theorem elimSet (h : T.proves (.imp p q)) {x : Nat} (a : ¬q.free true x) :
    T.proves (.imp (.exSet x p) q) :=
  .rule (n := 1) (p := fun _ => p.imp q) (Rule.elimSet rfl a) (fun _ => h)

theorem chain (h : T.proves (.imp p q)) (g : T.proves (.imp q r)) : T.proves (.imp p r) :=
  prop2 h g fun _ a b => holds_imp.mpr ((holds_imp.mp b) ∘ (holds_imp.mp a))

structure Cond (T : Theory) where
  fact : Formula
  ok : ¬T.proves fact.neg

namespace Cond

instance : Preorder (Cond T) where
  le c d := T.proves (.imp c.fact d.fact)
  le_refl _ := tautology (fun _ => holds_imp.mpr id)
  le_trans _ _ _ a b := chain a b

def pushes (c : Cond T) (p : Formula) := T.proves (.imp c.fact p)

theorem strengthen {c d : Cond T} (l : d ≤ c) (h : c.pushes p) : d.pushes p :=
  chain l h

theorem apply_imp (c : Cond T) (hp : c.pushes p) (h : T.proves (.imp p q)) :
    c.pushes q := chain hp h

theorem close (c : Cond T) (a : c.pushes p) (b : c.pushes p.neg) : False :=
  c.ok (prop2 a b fun _ i j => holds_neg.mpr fun h =>
    holds_neg.mp (holds_imp.mp j h) (holds_imp.mp i h))

theorem add (c : Cond T) (h : ¬c.pushes p.neg) : ∃ d ≤ c, d.pushes p := by
  have u : ¬T.proves (.neg (.and c.fact p)) :=
    fun t => h (prop1 t fun _ v => holds_imp.mpr fun a => holds_neg.mpr fun b =>
      holds_neg.mp v (holds_and.mpr ⟨a,b⟩))
  exact ⟨⟨_,u⟩,tautology fun _ => holds_imp.mpr fun t => (holds_and.mp t).1,
    tautology fun _ => holds_imp.mpr fun t => (holds_and.mp t).2⟩

theorem choose_num (c : Cond T) {x : Nat} (t : c.pushes (.ex x p)) :
    ∃ d ≤ c, ∃ y q, Ren (update id x y) id p q ∧ d.pushes q := by
  let y := max c.fact.bound p.bound
  have a : ¬c.fact.free false y := fun h => (free_lt h).not_ge (le_max_left _ _)
  have b : ¬p.free false y := fun h => (free_lt h).not_ge (le_max_right _ _)
  obtain ⟨q, r, i, f⟩ := p.fresh_num x y b
  have h : T.proves (.imp (.ex x p) (.ex y q)) :=
    elim (logic (.introNum i)) (fun u => f u.2)
  have n : ¬c.pushes q.neg := by
    intro bad
    have j : T.proves (.imp q c.fact.neg) :=
      prop1 bad fun _ l => holds_imp.mpr fun m => holds_neg.mpr fun v =>
        holds_neg.mp (holds_imp.mp l v) m
    have k : c.pushes c.fact.neg := c.apply_imp (c.apply_imp t h) (elim j a)
    exact c.close (le_refl c) k
  obtain ⟨d,l,t⟩ := c.add n
  exact ⟨d,l,y,q,r,t⟩

theorem choose_set (c : Cond T) {x : Nat} (t : c.pushes (.exSet x p)) :
    ∃ d ≤ c, ∃ y q, Ren id (update id x y) p q ∧ d.pushes q := by
  let y := max c.fact.bound p.bound
  have a : ¬c.fact.free true y := fun h => (free_lt h).not_ge (le_max_left _ _)
  have b : ¬p.free true y := fun h => (free_lt h).not_ge (le_max_right _ _)
  obtain ⟨q, r, i, f⟩ := p.fresh_set x y b
  have h : T.proves (.imp (.exSet x p) (.exSet y q)) :=
    elimSet (logic (.introSet i)) (fun u => f u.2)
  have n : ¬c.pushes q.neg := by
    intro bad
    have j : T.proves (.imp q c.fact.neg) :=
      prop1 bad fun _ l => holds_imp.mpr fun m => holds_neg.mpr fun v =>
        holds_neg.mp (holds_imp.mp l v) m
    have k : c.pushes c.fact.neg := c.apply_imp (c.apply_imp t h) (elimSet j a)
    exact c.close (le_refl c) k
  obtain ⟨d,l,t⟩ := c.add n
  exact ⟨d,l,y,q,r,t⟩

def settles (p : Formula) (c : Cond T) : Prop :=
  c.pushes p.neg ∨ (c.pushes p ∧
    (∀ x t, p = .ex x t → ∃ y q, Ren (update id x y) id t q ∧ c.pushes q) ∧
    (∀ x t, p = .exSet x t → ∃ y q, Ren id (update id x y) t q ∧ c.pushes q))

theorem dense (p : Formula) (c : Cond T) : ∃ d ≤ c, settles p d := by
  by_cases a : c.pushes p.neg
  · exact ⟨c,le_rfl,.inl a⟩
  obtain ⟨d,l,t⟩ := c.add a
  cases p with
  | ex x f =>
    obtain ⟨e,m,y,q,r,v⟩ := d.choose_num t
    exact ⟨e,m.trans l,.inr ⟨strengthen m t,fun _ _ eq => by cases eq; exact ⟨_,_,r,v⟩,
      fun _ _ eq => by cases eq⟩⟩
  | exSet x f =>
    obtain ⟨e,m,y,q,r,v⟩ := d.choose_set t
    exact ⟨e,m.trans l,.inr ⟨strengthen m t,fun _ _ eq => (by cases eq),
      fun _ _ eq => by cases eq; exact ⟨_,_,r,v⟩⟩⟩
  | _ => exact ⟨d,l,.inr ⟨t,fun _ _ eq => (by cases eq),fun _ _ eq => by cases eq⟩⟩

end Cond
end Theory
end OneY.PairPTO.ACA.Second
