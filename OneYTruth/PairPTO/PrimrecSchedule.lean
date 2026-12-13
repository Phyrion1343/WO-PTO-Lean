import Mathlib.Computability.Primrec.List
import OneY.PairPTO.ThresholdCode

/-!
# Primitive recursion for the actual fair schedule

The executable schedule walks the diagonals of the lattice. We use
that very walk for decoding and the index identity for the explicit
bound on birth times.
-/

namespace OneY.PairPTO.Source.Code

open Schedule

theorem primrec_index : Primrec₂ index := by
  have sum : Primrec (fun p : Nat × Nat => p.1 + p.2) := Primrec.nat_add
  exact Primrec₂.mk (Primrec.nat_add.comp
    (Primrec.nat_div.comp (Primrec.nat_mul.comp sum (Primrec.succ.comp sum))
      (Primrec.const 2)) Primrec.fst)

theorem primrec_code : Primrec₂ code :=
  primrec_index.of_eq index_eq

theorem primrec_publicTime : Primrec publicTime :=
  primrec_code.comp (Primrec.const 0) (primrec_code.comp (Primrec.const 0)
    (primrec_code.comp (Primrec.const 0) (primrec_code.comp (Primrec.const 1) Primrec.id)))

private def advance (p : Nat × Nat) : Nat × Nat :=
  if p.2 = 0 then (0, p.1 + 1) else (p.1 + 1, p.2 - 1)

private theorem primrec_advance : Primrec advance := by
  unfold advance
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    ((Primrec.const 0).pair (Primrec.succ.comp Primrec.fst))
    ((Primrec.succ.comp Primrec.fst).pair (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))

theorem primrec_split : Primrec Schedule.split := by
  have step : Primrec₂ (fun (_ : Nat) p => advance p) :=
    primrec_advance.comp₂ Primrec₂.right
  refine (Primrec.nat_rec₁ (0,0) step).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Schedule.split]
    change advance (Nat.rec (motive := fun _ => Nat × Nat) (0,0) (fun _ p => advance p) n) = _
    rw [ih]
    rfl

theorem primrec_schedule : Primrec (fun t =>
    let a := Source.schedule t
    (a.k, a.p, a.c, a.u)) := by
  have a := primrec_split
  have b := primrec_split.comp (Primrec.snd.comp a)
  have c := primrec_split.comp (Primrec.snd.comp b)
  have d := primrec_split.comp (Primrec.snd.comp c)
  exact (Primrec.fst.comp a).pair ((Primrec.fst.comp b).pair
    ((Primrec.fst.comp c).pair (Primrec.fst.comp d)))

end OneY.PairPTO.Source.Code
