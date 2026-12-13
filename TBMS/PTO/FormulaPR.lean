import TBMS.PTO.FormulaTower
import OneYTruth.ACA.UniformPR

namespace TBMS.PTO.Sentence
open OneY.PairPTO.ACA Second Formula

def encodeMoreWith (a b c : Nat) (_ n : Nat) := Nat.pair 6 (Nat.pair 0 (Nat.pair 6 (Nat.pair 1
  (Nat.pair 4 (Nat.pair a (Nat.pair 4 (Nat.pair b
    (Nat.pair 6 (Nat.pair 2 (Nat.pair 4 (Nat.pair c n)))))))))))

def aux (a b c : Formula) : Nat → Formula
  | 0 => all 0 (.eq 0 0)
  | d+1 => .exSet 0 (.exSet 1 (.and a (.and b (.exSet 2 (.and c (aux a b c d))))))

def auxScheme (a b c d₀ : Formula) (d : Nat) := Formula.exSet 2 (.and d₀ (aux a b c (d+1)))

theorem agree (n : Nat) : chain n = aux (copy body) wellFounded equalSets n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,ih,aux,more]

theorem agree' : scheme = auxScheme (copy body) wellFounded equalSets natural := by
  funext d
  rw [scheme,auxScheme,agree]

set_option maxRecDepth 4096

theorem encodeMore_pr (a b c : Nat) : Primrec₂ (encodeMoreWith a b c) := by
  exact Primrec₂.mk (Primrec₂.natPair.comp (Primrec.const 6)
    (Primrec₂.natPair.comp (Primrec.const 0)
    (Primrec₂.natPair.comp (Primrec.const 6)
    (Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (Primrec.const a)
    (Primrec₂.natPair.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (Primrec.const b)
    (Primrec₂.natPair.comp (Primrec.const 6)
    (Primrec₂.natPair.comp (Primrec.const 2)
    (Primrec₂.natPair.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (Primrec.const c)
    Primrec.snd))))))))))))

variable (a b c d₀ : Formula)

theorem aux_pr : Primrec (fun n => formulaCode (aux a b c n)) := by
  let op := encodeMoreWith (formulaCode a) (formulaCode b) (formulaCode c)
  refine (Primrec.nat_rec₁ (formulaCode (aux a b c 0)) (encodeMore_pr (formulaCode a)
    (formulaCode b) (formulaCode c))).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change op n (Nat.rec (motive:=fun _ => Nat) (formulaCode (aux a b c 0)) op n) = _
    rw [ih]
    rfl

theorem generic_pr : Primrec (fun n => formulaCode (auxScheme a b c d₀ n)) :=
  Uniform.Family.exSet 2 ((Uniform.Family.const d₀).and
    (q := fun n => aux a b c (n+1)) ((aux_pr a b c).comp Primrec.succ))

theorem scheme_pr : Primrec (fun n => formulaCode (scheme n)) := by
  rw [agree']
  exact generic_pr _ _ _ _

private theorem inc (a b c n v : Nat) : v < encodeMoreWith a b c n v := by
  have four (x : Nat) : x < Nat.pair 4 x := (Nat.right_le_pair 0 x).trans_lt (Nat.pair_lt_pair_left x (by decide : 0 < 4))
  have i := (Nat.right_le_pair c v).trans_lt (four _)
  have i := i.trans_le (Nat.right_le_pair 2 _)
  have i := i.trans_le (Nat.right_le_pair 6 _)
  have i := i.trans_le (Nat.right_le_pair b _)
  have i := i.trans_le (Nat.right_le_pair 4 _)
  have i := i.trans_le (Nat.right_le_pair a _)
  have i := i.trans_le (Nat.right_le_pair 4 _)
  have i := i.trans_le (Nat.right_le_pair 1 _)
  have i := i.trans_le (Nat.right_le_pair 6 _)
  have i := i.trans_le (Nat.right_le_pair 0 _)
  have i := i.trans_le (Nat.right_le_pair 6 _)
  exact i

private theorem depth (n : Nat) : n ≤ formulaCode (aux a b c n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact ih.trans_lt (inc (formulaCode a) (formulaCode b) (formulaCode c) n (formulaCode (aux a b c n)))

private theorem outer (a n : Nat) : n ≤ Nat.pair 6 (Nat.pair 2 (Nat.pair 4 (Nat.pair a n))) :=
  ((Nat.right_le_pair a n).trans (Nat.right_le_pair 4 _)).trans
    ((Nat.right_le_pair 2 _).trans (Nat.right_le_pair 6 _))

private theorem rec_range {f : Nat → Formula} {b : Nat → Nat}
    (hf : Primrec (fun n => formulaCode (f n))) (hb : Primrec b)
    (lt : ∀ n, n < b (formulaCode (f n))) :
    PrimrecPred (fun z => z ∈ formulaCode '' Set.range f) := by
  have p : PrimrecRel (fun i z => formulaCode (f i) = z) :=
    Primrec.eq.comp (hf.comp Primrec.fst) Primrec.snd
  apply (p.exists_lt.comp hb Primrec.id).of_eq
  intro z
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,lt i,rfl⟩

private theorem family_membership :
    PrimrecPred (fun z => z ∈ formulaCode '' Set.range (auxScheme a b c d₀)) := by
  refine rec_range (f:=auxScheme a b c d₀) (b:=fun i => i)
    (generic_pr a b c d₀) Primrec.id ?_
  intro n
  have code (f : Formula) : formulaCode (.exSet 2 (.and d₀ f)) =
      Nat.pair 6 (Nat.pair 2 (Nat.pair 4 (Nat.pair (formulaCode d₀) (formulaCode f)))) := rfl
  change n+1 ≤ formulaCode (.exSet 2 (.and d₀ (aux a b c (n+1))))
  rw [code]
  exact le_trans (depth a b c (n+1)) (outer (formulaCode d₀) (formulaCode (aux a b c (n+1))))

theorem theory_membership : PrimrecPred (fun z => z ∈ formulaCode '' theory) := by
  unfold theory
  rw [agree']
  exact family_membership _ _ _ _

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.theory_membership
