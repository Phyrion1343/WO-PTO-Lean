import OneYTruth.OmegaPTO.FairSumEnumeration

/-! The additional axioms have primitive recursive membership, as well
as primitive recursive enumeration. The argument bounds the two external
parameters by the Gödel number of their occurrence in the seed clause. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Second
open Nat.Partrec (Code)

private def mentions (i : Nat) : Fml → Bool
  | .rel j _ _ => i == j
  | .and p q => mentions i p || mentions i q
  | .neg p | .ex _ p => mentions i p
  | _ => false

private theorem mentioned {i : Nat} (hi : 2 ≤ i) (K r : Nat) (p : Fml)
    (h : mentions i p = true) :
    symbols K r 0 0 i ≤ formulaCode (copy K r p) := by
  induction p with
  | eq | pred => contradiction
  | rel j x y =>
    have e : i = j := beq_iff_eq.mp h
    subst j
    rw [copy, if_neg (not_lt_of_ge hi), formulaCode]
    exact (Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _)
  | and p q hp hq =>
    rw [mentions, Bool.or_eq_true] at h
    rw [copy, formulaCode]
    apply le_trans _ (Nat.right_le_pair _ _)
    exact h.elim (fun e => (hp e).trans (Nat.left_le_pair _ _))
      (fun e => (hq e).trans (Nat.right_le_pair _ _))
  | neg p ih => exact (ih h).trans (Nat.right_le_pair _ _)
  | ex x p ih => exact (ih h).trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))

private theorem numeral (n : Nat) : n ≤ Raw.runIndex (.const n) := by
  have c : n ≤ indexOf (.const n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (Code.encode_lt_comp .succ (.const n)).2)
  exact c.trans ((Code.encode_lt_comp (.const n) .left).1.trans
    ((Code.encode_lt_pair (.comp (.const n) .left) .right).1.trans
      (Code.encode_lt_comp Raw.equalCode (.pair (.comp (.const n) .left) .right)).2)).le

private theorem bounds (K n : Nat) : max K n ≤ formulaCode (scheme K n) := by
  have first : mentions 7 body = true := by decide
  have second : mentions 6 body = true := by decide
  have h₁ := mentioned (show 2 ≤ 7 by decide) K (n+1) body first
  have h₂ := mentioned (show 2 ≤ 6 by decide) K (n+1) body second
  have h : max K n ≤ formulaCode (copy K (n+1) body) :=
    max_le ((numeral K).trans h₁) (((Nat.le_succ n).trans (numeral (n+1))).trans h₂)
  unfold scheme reflection
  rw [formulaCode, formulaCode, formulaCode]
  exact h.trans ((Nat.left_le_pair _ _).trans ((Nat.right_le_pair _ _).trans
    ((Nat.right_le_pair _ _).trans ((Nat.right_le_pair _ _).trans
    ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))))))

private theorem rec_range {T : Set Formula} {f : Nat → Formula} {b : Nat → Nat}
    (ht : Set.range f = T) (hf : Primrec (fun n => formulaCode (f n))) (hb : Primrec b)
    (lt : ∀ n, n < b (formulaCode (f n))) :
    PrimrecPred (fun z => z ∈ formulaCode '' T) := by
  have p : PrimrecRel (fun i z => formulaCode (f i) = z) :=
    Primrec.eq.comp (hf.comp Primrec.fst) Primrec.snd
  subst T
  apply (p.exists_lt.comp hb Primrec.id).of_eq
  intro z
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,lt i,rfl⟩

theorem theory_membership (K : Nat) : PrimrecPred (fun z => z ∈ formulaCode '' theoryAt K) :=
  rec_range rfl (scheme_pr K) Primrec.succ (fun n =>
    Nat.lt_succ_of_le ((le_max_right _ _).trans (bounds K n)))

theorem union_membership : PrimrecPred (fun z => z ∈ formulaCode '' unionTheory) := by
  refine rec_range union_range union_pr (Primrec.nat_mul.comp Primrec.succ Primrec.succ) ?_
  intro i
  have h := Nat.pair_lt_max_add_one_sq i.unpair.1 i.unpair.2
  rw [Nat.pair_unpair, pow_two] at h
  exact h.trans_le (Nat.mul_le_mul (Nat.succ_le_succ (bounds _ _)) (Nat.succ_le_succ (bounds _ _)))

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.theory_membership
#print axioms OmegaY.PTO.Sentence.union_membership
