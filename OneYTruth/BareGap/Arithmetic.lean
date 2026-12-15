import OneYTruth.BareGap.Spectrum

/-! Extending a local model by the canonical program symbols. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Levels Check
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {σ : ℕ → U} {ζ : ℕ → U → Prop} {p : Formula} {n : ℕ}


theorem Base.original (b : Base p) : TestExtension.Original p := by
  apply TestExtension.sentences (C := Truth.checks) (k := 1) (exhaust := true)
  cases b with
  | outerBase h => exact .outerBase h
  | noEnum => exact .noEnum
  | choice => exact .choice
  | hc => exact .hc
  | vl => exact .vl

theorem original_chart : TestExtension.Original initialChart := by
  simp [initialChart,ordSet,transSet,address,Index.before,Index.onto,Index.compare,Index.row,
    Index.triple,TestExtension.Original,Formula.all,Formula.imp,bel,alt,iffF,TestExtension.pair]

theorem original_clock (k : ℕ) : TestExtension.Original (clock k) := by
  simp only [clock,TestExtension.Original,TestExtension.numeral,Index.times,TestExtension.op,
    TestExtension.matrix (Pure.succ_matrix _ _),bel,original_chart,true_and]
  all_goals trivial

theorem original_piece (k : ℕ) : TestExtension.Original (piece k) := by
  simp [piece,Formula.all,Formula.imp,bel,TestExtension.Original,original_clock,
    TestExtension.history,TestExtension.atRow]

theorem original_blocks (k : ℕ) : TestExtension.Original (blocks k) := by
  induction k <;> simp_all [blocks,TestExtension.Original,original_piece]

theorem original_minus (h : p ∈ minus n) : TestExtension.Original p := by
  rcases h with b|⟨_,rfl⟩
  · exact b.original
  simp [minusAx,tag,TestExtension.Original,original_blocks]

theorem name_local (M : Ground V) (s : LocalSupply M.toHeadData n) :
    ∃ K : Ground (TestExtension.extend M.toHeadData), LocalSupply K.toHeadData n ∧
      BareRun.Named K.toHeadData := by
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨K,t⟩ := (minus_models (V := TestExtension.extend M.toHeadData) n).mp
    (fun p e => (TestExtension.valid (TestExtension.agrees _) (original_minus e)).mp
      ((minus_models n).mpr ⟨M,s⟩ p e))
  exact ⟨K,t,TestExtension.extension_named _ _⟩

/-- The added truths have no real quantifiers after relativization.
Later we retain only the finitely many used by one proof. -/
def ax (p : Formula) : Formula := Eliminate.translate (tr p)

theorem ax_pure (p : Formula) : (ax p).firstOrder := Eliminate.first (tr_pure p)

def trueLocal (n : ℕ) := minus n ∪ ax '' numberTruth

theorem trueLocal_pure (h : p ∈ trueLocal n) : p.firstOrder := by
  rcases h with h|⟨p,_,rfl⟩
  · exact minus_pure h
  exact ax_pure p

theorem local_truth {Q : Declared.Order}
    (f : ∀ {U : Type} {V : ℕ → U → U → Prop} (M : Ground V), LocalSupply M.toHeadData n →
      BareRun.Named M.toHeadData → ModelOf numberTruth (Tests V) (Reals V) →
        IsStrictTotalOrder {x // Descent.inside (Tests V) Q.dom x}
          (fun x y => Tests V Q.rel x.val y.val) ∧
        Descent.OnDomain (Tests V) (Reals V) Q.dom Q.rel) :
    proves (trueLocal n) Q := by
  apply (proof_iff (fun _ h => trueLocal_pure h) _).mpr
  intro U inst V hyp
  obtain ⟨M,s⟩ := (minus_models n).mp (fun _ h => hyp _ (.inl h))
  obtain ⟨K,t,g⟩ := name_local M s
  apply (valid_wo M.toHeadData Q).mpr
  unfold Holds
  rw [← Eliminate.tests_eq]
  apply f K t g
  refine ⟨g.frame.aca.existsSet,?_⟩
  intro p e
  cases e with
  | number h =>
    rw [Eliminate.tests_eq]
    exact (valid_translation M.toHeadData p).mp (hyp _ (.inr ⟨p,h,rfl⟩))
  | induction => exact g.frame.aca.base _ .induction
  | comp a b => exact g.frame.aca.base _ (.comp a b)

#print axioms name_local
#print axioms local_truth
end OmegaY.PTO.Gap.Thin.Bare
