import OneYTruth.PairPTO.ScriptPR
import OneYTruth.PairPTO.ScriptBranch

/-! Primitive recursive domains of the geometric run trees. -/
namespace OneY.PairPTO.Scripts

theorem primrec_valid_comp {α : Type} [Primcodable α] {s n : α → Nat} {p : α → List Nat}
    (hs : Primrec s) (hn : Primrec n) (hp : Primrec p) :
    PrimrecPred fun z => (branch (s z)).valid (start (n z)) (p z) := by
  have seed := primrec_pack (D := fun _ => Scores.initial) hs hn
    (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  have run := primrec_evalB hs hp (Primrec.option_some.comp seed)
  refine (Primrec.eq.comp (Primrec.option_isSome.comp run) (Primrec.const true)).of_eq ?_
  intro z
  rw [valid_iff]
  change (evalB (s z) (p z) ((some (start (n z))).map (pack (s z)))).isSome = true ↔ _
  simp only [evalB_pack, Option.isSome_map]

theorem primrec_valid (s n : Nat) : PrimrecPred ((branch s).valid (start n)) :=
  primrec_valid_comp (Primrec.const s) (Primrec.const n) Primrec.id

theorem uniform_valid :
    PrimrecPred (fun z : Nat × Nat × List Nat => (branch z.1).valid (start z.2.1) z.2.2) :=
  primrec_valid_comp Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

end OneY.PairPTO.Scripts

#print axioms OneY.PairPTO.Scripts.uniform_valid
