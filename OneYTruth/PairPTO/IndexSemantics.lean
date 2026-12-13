import OneYTruth.PairPTO.Arithmetic
import OneYTruth.PairPTO.Presentation

/-! Program semantics via bounded computations. Only standard numbers
are used in these statements. -/
namespace OneY.PairPTO
open Nat.Partrec (Code)
open Calibration

def ProgramLt (c : Code) (x y : Nat) : Prop :=
  ∃ k : Nat, Code.evaln k c (Nat.pair x y) = some 1

theorem program_eq (P : Presentation) : ProgramLt P.index = P.lt := by
  funext x y
  apply propext
  change (∃ k, 1 ∈ Code.evaln k P.index (Nat.pair x y)) ↔ _
  rw [← Code.evaln_complete,P.computes,Part.mem_some_iff]
  by_cases h : P.lt x y <;> simp [h]

theorem program_in (M : Ideal) (c : Code) :
    M.Has (fun z : Nat × Nat => ProgramLt c z.1 z.2) := by
  refine M.ex_nat (A := Nat × Nat)
    (P := fun z k => Code.evaln k c (Nat.pair z.1 z.2) = some 1) ?_
  have input : Primrec (fun z : (Nat × Nat) × Nat =>
      ((z.2,c),Nat.pair z.1.1 z.1.2)) :=
    (Primrec.snd.pair (Primrec.const c)).pair
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
  exact M.pr (Primrec.eq.comp (Code.primrec_evaln.comp input) (Primrec.const (some 1)))

theorem program_total (P : Presentation) (x y : Nat) :
    ∃ k, Code.evaln k P.index (Nat.pair x y) = some 1 ∨
      Code.evaln k P.index (Nat.pair x y) = some 0 := by
  classical
  have v := Code.evaln_complete.mp (Part.eq_some_iff.mp (P.computes x y))
  obtain ⟨k,h⟩ := v
  refine ⟨k,?_⟩
  split at h
  · exact Or.inl h
  · exact Or.inr h

end OneY.PairPTO
#print axioms OneY.PairPTO.program_eq
#print axioms OneY.PairPTO.program_in
