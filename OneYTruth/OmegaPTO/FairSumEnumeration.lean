import OneYTruth.OmegaPTO.Theory
import OneYTruth.ACA.UniformPR

/-! Effective indexing of the actual external schemes, including the
union in which both the key arity and the layer bound vary. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Second
open Nat.Partrec (Code)

section
variable {k r : Nat → Nat} (hk : Primrec k) (hr : Primrec r)
include hk hr

private theorem symbols_pr (i : Nat) : Primrec (fun n => symbols (k n) (r n) 0 0 i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact Primrec.const _
  | 6 => exact Raw.runIndex_pr.comp (Code.primrec_const.comp hr)
  | 7 => exact Raw.runIndex_pr.comp (Code.primrec_const.comp hk)
  | 8 | 9 | _+10 => exact Primrec.const _

private theorem copy_pr (p : Fml) : Primrec (fun n => formulaCode (copy (k n) (r n) p)) := by
  induction p with
  | eq | pred => exact Primrec.const _
  | rel i x y =>
    by_cases e : i < 2
    · simp only [copy,if_pos e]
      exact Primrec.const _
    · simp only [copy,if_neg e,formulaCode]
      exact Primrec₂.natPair.comp (Primrec.const 1)
        (Primrec₂.natPair.comp (symbols_pr hk hr i) (Primrec.const _))
  | neg p h => exact Primrec₂.natPair.comp (Primrec.const 3) h
  | and p q h g =>
    exact Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp h g)
  | ex x p h =>
    exact Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp (Primrec.const x) h)

theorem scheme_pr_comp : Primrec (fun n => formulaCode (scheme (k n) (r n))) := by
  have h : Uniform.Family (fun n => copy (k n) (r n+1) body) :=
    copy_pr hk (Primrec.succ.comp hr) body
  exact Uniform.Family.exSet 0 (Uniform.Family.exSet 1 (h.and (Uniform.Family.const wellFounded)))
end

theorem scheme_pr (K : Nat) : Primrec (fun n => formulaCode (scheme K n)) :=
  scheme_pr_comp (Primrec.const _) Primrec.id

theorem union_pr : Primrec (fun n => formulaCode (flatten scheme n)) :=
  scheme_pr_comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

theorem union_range : Set.range (flatten scheme) = unionTheory :=
  flatten_eq _

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.scheme_pr
#print axioms OmegaY.PTO.Sentence.union_pr
#print axioms OmegaY.PTO.Sentence.union_range
