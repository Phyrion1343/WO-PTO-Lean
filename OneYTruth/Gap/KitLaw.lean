import OneYTruth.Gap.RunEquations

/-!
# The pairing sentence for the arithmetic reconstructed from the head

The numerical operations of the program model first receive pure
definitions from their evaluation graphs. Induction on these definitions
identifies them with the two operations used to construct the pairing.
-/
namespace OmegaY.PTO.Gap.Thin.KitLaw
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct
open Nat.Partrec (Code)
open BarePair (Term fst arg by_eq)

variable {U : Type} {V : ℕ → U → U → Prop}
    {W : ℕ → Num V → Num V → Prop}
    {H : HeadData V} {N : BareNumbers.Naturals H}
    {B : BareNumbers.Arithmetic H N} (P : BarePair.Pairing H N B)
    (A : Raw W) (z : A.zero = N.zero) (s : A.S = N.S)
    (p : A.pair = P.pair) (r : A.run = BareRun.run H)

def defines (c : Code) (f : Num V → Num V → Num V)
    (eval : ∀ x y, A.run c (A.pair x y) (f x y)) : PairGraph.Defines H f :=
  BareRun.defines P c f fun x y t => by
    rw [← r,← p]
    exact ⟨fun h => A.functional _ _ _ _ h (eval x y),fun e => e.symm ▸ eval x y⟩

noncomputable def addDef : PairGraph.Defines H (PA.numbers A).plus :=
  defines P A p r PA.add _ (PA.numbers A).add_eval

noncomputable def mulDef : PairGraph.Defines H (PA.numbers A).times :=
  defines P A p r PA.mul _ (PA.numbers A).mul_eval

include P z s p r

theorem plus (x : Num V) : ∀ i, (PA.numbers A).plus x i = B.plus x i := by
  apply by_eq N (Term.binary (addDef P A p r) (fst H x x) (arg H _ _))
    (Term.binary B.addDef (fst H _ _) (arg H _ _))
  · rw [B.add_zero,← z,(PA.numbers A).add_zero]
  · intro i e
    rw [B.add_step,← s,(PA.numbers A).add_step,e]

theorem times (x : Num V) : ∀ i, (PA.numbers A).times x i = B.times x i := by
  apply by_eq N (Term.binary (mulDef P A p r) (fst H x x) (arg H _ _))
    (Term.binary B.mulDef (fst H _ _) (arg H _ _))
  · rw [B.mul_zero,← z,(PA.numbers A).mul_zero]
  · intro i e
    rw [B.mul_step,← s,(PA.numbers A).mul_step,e,plus P A z s p r]

theorem law (order : W lessIndex = fun x y => Mem V x.val y.val) :
    PA.PairLaw A (PA.numbers A) := by
  intro x y
  simp only [order,p,plus P A z s p r,times P A z s p r]
  exact P.law x y

#print axioms plus
#print axioms times
#print axioms law
end OmegaY.PTO.Gap.Thin.KitLaw
