import OneYTruth.BareGap.Comparison
import OneYTruth.Gap.AuxTransfer

/-! Rank transfer requires a copy of the old head only. The outer universe
may vary with the number of blocks. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback
open Aux

variable {n : ℕ} {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

def Placed (n : ℕ) (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop) : Prop :=
  ∃ (U : Type) (V : ℕ → U → U → Prop) (M : Ground V),
    Global M.toHeadData n ∧ Nonempty (RankTransfer.Placement M.toHeadData W D)

theorem Placed.back (h : Placed n W D) {Q : Declared.Order}
    (p : proves (plus n) Q) : Induct D (Declared.padded W Q.dom Q.rel) := by
  obtain ⟨U,V,M,g,⟨P⟩⟩ := h
  letI : Nonempty U := ⟨M.omega⟩
  obtain ⟨K,b⟩ := named M.toHeadData
  have m : ModelOf paBase (Eliminate.relation M.toHeadData) (Reals V) := by
    rw [← Eliminate.tests_eq]
    exact b.frame.aca
  letI : Nonempty (Num V) := b.frame.sorts.num
  exact P.lift _ _ (minima m (Declared.induction m ((plus_iff n Q).mp p M g).2))

theorem Placed.of_model (hn : 0 < n) {U : Type} {V : ℕ → U → U → Prop}
    (M : Thin.Model true 0 V) (P : RankTransfer.Placement M.toHeadData W D) :
    Placed n W D :=
  ⟨U,V,⟨M.toHeadData,M.ac,M.hc,M.vl,M.no⟩,of_G1 M hn,⟨P⟩⟩

theorem Placed.restrict {k : ℕ} (hk : 0 < k) (le : k ≤ n)
    (p : Placed n W D) : Placed k W D := by
  obtain ⟨U,V,M,g,P⟩ := p
  exact ⟨U,V,M,g.restrict hk le,P⟩

#print axioms Placed.back
end OmegaY.PTO.Gap.Thin.Bare
