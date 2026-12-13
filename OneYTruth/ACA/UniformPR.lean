import OneYTruth.ACA.UniformFormula
import OneYTruth.ACA.RawPA

/-!
# Primitive recursive enumeration of the nonlogical schemes

The Gödel code has one constructor tag followed by its ordered payload.
A pair of program texts enumerates the individual arithmetic clauses.
The index for each of the two 1-Y schemes is the ordinary fragment number.
-/
namespace OneY.PairPTO.ACA.Second
open Nat.Partrec (Code)

def formulaCode : Formula → Nat
  | .eq x y => Nat.pair 0 (Nat.pair x y)
  | .rel r x y => Nat.pair 1 (Nat.pair r (Nat.pair x y))
  | .mem x X => Nat.pair 2 (Nat.pair x X)
  | .neg p => Nat.pair 3 (formulaCode p)
  | .and p q => Nat.pair 4 (Nat.pair (formulaCode p) (formulaCode q))
  | .ex x p => Nat.pair 5 (Nat.pair x (formulaCode p))
  | .exSet X p => Nat.pair 6 (Nat.pair X (formulaCode p))

theorem formulaCode_injective : Function.Injective formulaCode := by
  intro p
  induction p <;> intro q <;> cases q <;>
    simp only [formulaCode,Nat.pair_eq_pair] <;> simp_all <;> grind

namespace Uniform

private theorem sym_pr (i : Nat) : Primrec (fun n => symbols n i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact Primrec.const _
  | 6 => exact uniformLayer_pr
  | k+7 => exact Primrec.const _

private theorem copy_pr (p : Fml) : Primrec (fun n => formulaCode (copy n p)) := by
  induction p with
  | eq | pred => exact Primrec.const _
  | rel i x y =>
    by_cases e : i < 2
    · simp only [copy,if_pos e]
      exact Primrec.const _
    · simp only [copy,if_neg e,formulaCode]
      exact Primrec₂.natPair.comp (Primrec.const 1)
        (Primrec₂.natPair.comp (sym_pr i) (Primrec.const _))
  | neg p h => exact Primrec₂.natPair.comp (Primrec.const 3) h
  | and p q h k =>
    exact Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp h k)
  | ex x p h =>
    exact Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp (Primrec.const x) h)

end Uniform

def Uniform.Family (p : Nat → Formula) := Primrec (fun n => formulaCode (p n))

namespace Uniform.Family
variable {p q : Nat → Formula} {r : Nat → Nat}

theorem neg (h : Family p) : Family (fun n => .neg (p n)) :=
  Primrec₂.natPair.comp (Primrec.const 3) h

theorem and (h : Family p) (k : Family q) : Family (fun n => .and (p n) (q n)) :=
  Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp h k)

theorem ex (i : Nat) (h : Family p) : Family (fun n => .ex i (p n)) :=
  Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp (Primrec.const i) h)

theorem exSet (i : Nat) (h : Family p) : Family (fun n => .exSet i (p n)) :=
  Primrec₂.natPair.comp (Primrec.const 6) (Primrec₂.natPair.comp (Primrec.const i) h)

theorem rel (x y : Nat) (h : Primrec r) : Family (fun n => .rel (r n) x y) :=
  Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp h (Primrec.const (Nat.pair x y)))

theorem const (p : Formula) : Family (fun _ => p) := Primrec.const (formulaCode p)

theorem imp (h : Family p) (k : Family q) : Family (fun n => .imp (p n) (q n)) :=
  (h.and k.neg).neg

theorem all (i : Nat) (h : Family p) : Family (fun n => .all i (p n)) :=
  (ex i h.neg).neg
end Uniform.Family

open Uniform.Family in
theorem uniformF_pr : Primrec (fun n => formulaCode (uniformF n)) := by
  have h : Uniform.Family (fun n => Uniform.copy (n+1) PairClause.body) :=
    (Uniform.copy_pr PairClause.body).comp Primrec.succ
  exact exSet 0 (exSet 1 (h.and (const Uniform.wellFounded)))

open Uniform.Family in
theorem uniformG_pr : Primrec (fun n => formulaCode (uniformG n)) := by
  have a := rel 0 1 (uniformStart_pr.comp Primrec.succ)
  have b := rel 0 1 (uniformRound_pr.comp Primrec.succ)
  have t := a.and (const (.mem 1 0))
  have v := b.and (const (.mem 1 0))
  exact (exSet 0 ((ex 0 (ex 1 t)).and (all 0 ((const (.mem 0 0)).imp (ex 1 v))))).neg

namespace RawSyntax
open Denumerable

theorem plain_pr : Primrec plain := by
  let A := Code × Code × Code × Code × Code
  have fst : Primrec (fun z : A => z.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have snd : Primrec (fun z : A => z.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h := Code.primrec_recOn (Primrec.id : Primrec (id : Code → Code))
    (Primrec.const Code.zero) (Primrec.const Code.succ)
    (Primrec.const Code.left) (Primrec.const Code.right)
    (pr := fun _ _ _ => Code.pair) (Code.primrec₂_pair.comp fst snd)
    (co := fun _ _ _ => Code.comp) (Code.primrec₂_comp.comp fst snd)
    (pc := fun _ _ _ => Code.prec) (Code.primrec₂_prec.comp fst snd)
    (rf := fun _ _ _ => Code.zero) (Primrec.const Code.zero)
  apply h.of_eq
  intro x
  induction x <;> simp_all only [id,plain]

private abbrev Good (p : Code × Code → Fml) :=
  Primrec (fun z => formulaCode (liftF (p z)))

variable {p q : Code × Code → Fml} {c : Code × Code → Code}
  {i : Code × Code → Nat}

private theorem constant (a : Fml) : Good (fun _ => a) := Primrec.const _

private theorem and_p (hp : Good p) (hq : Good q) : Good (fun z => .and (p z) (q z)) :=
  Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp hp hq)

private theorem neg_p (hp : Good p) : Good (fun z => .neg (p z)) :=
  Primrec₂.natPair.comp (Primrec.const 3) hp

private theorem ex_p (hi : Primrec i) (hp : Good p) : Good (fun z => .ex (i z) (p z)) :=
  Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp hi hp)

private theorem run_p (hc : Primrec c) (x y : Nat) : Good (fun z => run (c z) x y) :=
  Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp (Raw.runIndex_pr.comp hc) (Primrec.const (Nat.pair x y)))

private theorem call_p (hc : Primrec c) (x y k : Nat) : Good (fun z => call (c z) x y k) :=
  ex_p (Primrec.const 10) (and_p (constant _) (run_p hc _ _))

private theorem rel_p (hi : Primrec i) (x y : Nat) : Good (fun z => .rel (i z) x y) :=
  Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp hi (Primrec.const (Nat.pair x y)))

private theorem tag_p (hi : Primrec i) : Good (fun z => tag (i z)) :=
  neg_p (ex_p hi (neg_p (fromEq hi)))
where
  fromEq (hi : Primrec i) : Good (fun z => Fml.eq (i z) (i z)) :=
    Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp hi hi)


private theorem all_p (i : Nat) (hp : Good p) : Good (fun z => Transfer.all' i (p z)) :=
  neg_p (ex_p (Primrec.const i) (neg_p hp))

private theorem arr_p (hp : Good p) (hq : Good q) : Good (fun z => Transfer.arr (p z) (q z)) :=
  neg_p (and_p hp (neg_p hq))

private theorem iff_p (hp : Good p) (hq : Good q) : Good (fun z => Transfer.iff' (p z) (q z)) :=
  and_p (arr_p hp hq) (arr_p hq hp)

private theorem call3_p (hc : Primrec c) (x y k v : Nat) :
    Good (fun z => call₃ (c z) x y k v) :=
  ex_p (Primrec.const 9) (and_p (constant _) (call_p hc _ _ _))

private theorem basic_p : Good (fun z => basic z.1) := by
  have f : Primrec (@Prod.fst Code Code) := Primrec.fst
  exact and_p
    (all_p 0 (all_p 1 (all_p 2 (arr_p (run_p f 0 1)
      (arr_p (run_p f 0 2) (constant (.eq 1 2)))))))
    (and_p (all_p 0 (ex_p (Primrec.const 1) (run_p (plain_pr.comp f) 0 1))) (constant _))

private theorem test_p : Good (fun z => test z.1) := by
  have f : Primrec (@Prod.fst Code Code) := Primrec.fst
  exact all_p 0 (all_p 1 (iff_p (rel_p (indexOf_pr.comp f) 0 1)
    (ex_p (Primrec.const 2) (and_p (constant _)
      (ex_p (Primrec.const 3) (and_p (constant _) (call_p f 0 1 3)))))))

private theorem eval_p : Good (fun z => eval z.1 z.2) := by
  have f : Primrec (@Prod.fst Code Code) := Primrec.fst
  have g : Primrec (@Prod.snd Code Code) := Primrec.snd
  exact and_p
    (all_p 0 (all_p 1 (iff_p (run_p (Code.primrec₂_pair.comp f g) 0 1)
      (ex_p (Primrec.const 2) (ex_p (Primrec.const 3) (and_p (run_p f 0 2)
        (and_p (run_p g 0 3) (constant _))))))))
    (all_p 0 (all_p 1 (iff_p (run_p (Code.primrec₂_comp.comp f g) 0 1)
      (ex_p (Primrec.const 2) (and_p (run_p g 0 2) (run_p f 2 1))))))

private theorem recurse_p : Good (fun z => recurse z.1 z.2) := by
  have f : Primrec (@Prod.fst Code Code) := Primrec.fst
  have g : Primrec (@Prod.snd Code Code) := Primrec.snd
  have h := Code.primrec₂_prec.comp f g
  have start := iff_p (call_p h 0 2 1) (run_p f 0 1)
  have step := iff_p (call_p h 0 3 2) (ex_p (Primrec.const 4)
    (and_p (call_p h 0 1 4) (call3_p g 0 1 4 2)))
  exact and_p
    (all_p 0 (all_p 1 (ex_p (Primrec.const 2) (and_p (constant _) start))))
    (all_p 0 (all_p 1 (all_p 2 (ex_p (Primrec.const 3) (and_p (constant _) step)))))

private theorem search_p : Good (fun z => search z.1) := by
  have f : Primrec (@Prod.fst Code Code) := Primrec.fst
  have earlier := all_p 4 (arr_p (constant (lt 4 1).neg) (arr_p (constant (lt 4 2))
    (ex_p (Primrec.const 5) (and_p (call_p f 0 4 5) (constant (Fml.eq 5 3).neg)))))
  have result := iff_p (call_p (Code.primrec_rfind'.comp f) 0 1 2)
    (and_p (constant (lt 2 1).neg) (and_p (call_p f 0 2 3) earlier))
  exact all_p 0 (all_p 1 (all_p 2 (ex_p (Primrec.const 3) (and_p (constant _) result))))

theorem sentence_pr : Primrec (fun z : Code × Code => formulaCode (sentence z.1 z.2)) :=
  and_p (tag_p (Primrec₂.natPair.comp (indexOf_pr.comp Primrec.fst) (indexOf_pr.comp Primrec.snd)))
    (and_p basic_p (and_p (constant order) (and_p (constant coding)
      (and_p test_p (and_p eval_p (and_p recurse_p search_p))))))

end RawSyntax

def rawAt (n : Nat) : Formula :=
  RawSyntax.sentence (Denumerable.ofNat Code n.unpair.1) (Denumerable.ofNat Code n.unpair.2)

theorem rawAt_pr : Primrec (fun n => formulaCode (rawAt n)) := by
  let d := fun n : Nat =>
    (Denumerable.ofNat Code n.unpair.1,Denumerable.ofNat Code n.unpair.2)
  have hd : Primrec d := ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)).pair
    ((Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.unpair))
  have e : (fun n => formulaCode (RawSyntax.sentence (d n).1 (d n).2)) =
      (fun n => formulaCode (rawAt n)) :=
    funext fun n => congrArg formulaCode
      (show RawSyntax.sentence (d n).1 (d n).2 = rawAt n from rfl)
  exact e ▸ RawSyntax.sentence_pr.comp hd

theorem rawAt_range : Set.range rawAt = rawBase := by
  ext p
  constructor
  · rintro ⟨n,rfl⟩
    exact raw_sentence _ _
  · exact fun h => ⟨RawSyntax.header p,Eq.symm h⟩

def paAt : Nat → Formula
  | 0 => liftF PA.axiomPair
  | n+1 => rawAt n

theorem paAt_pr : Primrec (fun n => formulaCode (paAt n)) := by
  have t := Primrec.ite (Primrec.eq.comp (Primrec.id : Primrec (id : Nat → Nat)) (Primrec.const 0))
    (Primrec.const (formulaCode (liftF PA.axiomPair))) (rawAt_pr.comp Primrec.pred)
  apply t.of_eq
  rintro (_|n) <;> simp [paAt]

theorem paAt_range : Set.range paAt = paBase := by
  ext p
  rw [paBase,← rawAt_range]
  constructor
  · rintro ⟨_|n,rfl⟩
    · exact .inr rfl
    · exact .inl ⟨n,rfl⟩
  · rintro (⟨n,rfl⟩|e)
    · exact ⟨n+1,rfl⟩
    · exact ⟨0,Eq.symm (Set.mem_singleton_iff.mp e)⟩

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.uniformF_pr
#print axioms OneY.PairPTO.ACA.Second.uniformG_pr
#print axioms OneY.PairPTO.ACA.Second.paAt_pr
#print axioms OneY.PairPTO.ACA.Second.paAt_range

