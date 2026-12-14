import OneYTruth.Gap.GOneSumTransfer
import OneYTruth.Gap.GOneTables
import OneYTruth.Gap.Conventions

/-! Reduction to the dynamic pair sentence over the unchanged one-dimensional
theory. The WO conclusion passes through arithmetic elimination, keeping
the exact index of the resulting total primitive recursive program. -/
namespace OmegaY.PTO.Gap.Original
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct

def ReadPair : Prop :=
  ∀ {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
    {N : Num V} {T : Fin 1 → U} {R : GOne.Edges H},
    Frame V (fun _ => True) →
    (letI := Canonical.numOrder H; KeyDecode.Numbers A) →
    PA.PairLaw A (PA.numbers A) → NatPlus.Mixed H A → Graph.HC (part V) →
    RowMatrix.Represents H A T R → GOneRead.Rows H A N R → GOneCalc.Witness A (Reals V) N

theorem pair_of_read (readPair : ReadPair) :
    Derives outer (Defined.axioms true 0) (tr GOneCalc.statement) := by
  apply Defined.proof_iff.mpr
  intro U _ V M g
  obtain ⟨A,h,law,mix,_⟩ := g.arithmetic
  intro ρ η _
  apply (GOneCalc.real_statement A).mpr
  intro n
  obtain ⟨T,R,p,r⟩ := GOne.tables M g h law mix n
  exact readPair g.frame h law mix M.hc p r

theorem witness_of_pair (blocks : GOneSum.BlockInduction)
    (p : Derives outer (Defined.axioms true 0) (tr GOneCalc.statement)) :
    ∃ P : Presentation, NoSearch P.index ∧ proves 0 (Declared.ofFull P) ∧
      Ordinal.type OneY.Numeric.GeneratedLt < P.otp := by
  obtain ⟨P,ns,d,g⟩ := GOneSum.strong blocks
  have w : Derives outer (Defined.axioms true 0) (tr (strongWO P.index)) :=
    Reduct.lift (Δ:={GOneCalc.statement}) d (by
      intro q h
      rw [Set.mem_singleton_iff.mp h]
      exact p)
  exact ⟨P,ns,(proves_iff _ _).mpr (Declared.accepts P (Reduct.same_program w)),g⟩

#print axioms pair_of_read
#print axioms witness_of_pair
end OmegaY.PTO.Gap.Original
