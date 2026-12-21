import OneYTruth.WeakTR.MinHot
import OneYTruth.WeakTR.SuffixLast

/-! Primitive recursive bounded tests over local parent references. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


open Seed

variable {α : Type} [Primcodable α]

theorem all_lt_pr {p : α → ℕ → Prop} {f : α → ℕ} (a : Primrec f)
    (b : PrimrecPred fun z : α × ℕ => p z.1 z.2) :
    PrimrecPred fun t => ∀ x < f t, p t x := by
  classical
  let g (t : α) (y : ℕ × Bool) := y.2 && decide (p t y.1)
  have h : Primrec₂ g := by
    apply Primrec₂.mk
    exact (Primrec.dom_bool₂ Bool.and).comp (Primrec.snd.comp Primrec.snd)
      ((b.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))).decide)
  have e (t : α) (n : ℕ) : Nat.rec true (fun i v => g t (i,v)) n = true ↔
      ∀ x < n, p t x := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [g,Bool.and_eq_true,decide_eq_true_eq] at ih ⊢
      rw [ih]
      exact ⟨fun ⟨u,v⟩ x l => (Nat.lt_succ_iff.mp l).eq_or_lt.elim
        (fun t => t.symm ▸ v) (u x),fun k => ⟨fun x l => k x (Nat.lt_succ_of_lt l),
          k _ (Nat.lt_succ_self _)⟩⟩
  exact (Primrec.eq.comp (Primrec.nat_rec' a (Primrec.const true) h)
    (Primrec.const true)).of_eq (fun t => e t _)

theorem clip_pr {a : α → ℕ} {p : α → Option ℕ} (d : Primrec a) (e : Primrec p) :
    Primrec fun t => localRef (a t) (p t) := by
  let g (t : α) (x : ℕ) := if x < a t then (none : Option ℕ) else some (x - a t)
  have h : Primrec₂ g := Primrec₂.mk
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (d.comp Primrec.fst))
      (Primrec.const none) (Primrec.option_some.comp
        (Primrec.nat_sub.comp Primrec.snd (d.comp Primrec.fst))))
  apply (Primrec.option_casesOn e (Primrec.const none) h).of_eq
  intro t
  cases p t <;> rfl

#print axioms all_lt_pr
#print axioms clip_pr

end Script

end OneY.WeakTR
