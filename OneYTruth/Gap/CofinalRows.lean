import OneYTruth.Gap.SegmentBound
import OneYTruth.Gap.HullSupply
import OneYTruth.Gap.RowGrid

/-!
Cofinality needs no pointwise identification. For each k, use the last
row of dimension k+2 for the target, band, and k price coordinates.
The boundedness of the WO spectrum is independent of the upper argument.
-/
namespace OmegaY.PTO.Gap
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct InternalHull
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {i k r : ℕ}

namespace Thin

def BuildRows (k r : ℕ) : Prop :=
  ∀ {U : Type} {V : ℕ → U → U → Prop}
    (M : Universe Truth.checks (k+2) true V) (A : Raw (Tests V)),
    PairGraph.Defines M.toHeadData A.pair →
    PairGraph.Defines M.toHeadData (TupleCode.Digit A) →
    letI := numOrder M.toHeadData
    KeyDecode.Numbers A →
    ∃ (T : Fin (r+1) → U) (R : InternalHull.Rel k (r+1) (Axis M.toHeadData)),
      RowMatrix.Represents M.toHeadData A T R ∧
      InternalHull.Rows (DiagramCode.language M.toHeadData A k (r+1)) R (a M.toHeadData)

def BuildListings (k : ℕ) : Prop :=
  ∀ {U : Type} {V : ℕ → U → U → Prop} (M : Universe Truth.checks (k+2) true V),
    Nonempty (HullClosure.Listings M.toHeadData)

theorem BuildRows.proof (b : BuildRows k r) (l : BuildListings k) :
    Derives outer (Defined.axioms true (k+1)) (tr (Sentence.scheme k r)) := by
  apply Defined.proof_iff.mpr
  intro U _ V M g
  obtain ⟨A,h,law,mix,_⟩ := g.arithmetic
  let H := M.toHeadData
  letI := numOrder H
  let F := g.frame
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  obtain ⟨T,R,rep,rows⟩ := b M A (PairGraph.binary H F A law plus times) D h
  obtain ⟨L⟩ := l M
  have s : Segments H A k r :=
    ⟨T,R,rep,rows,HullClosure.chains rep F h law mix M.hc M.no L⟩
  exact (Segments.read M g h law mix s).valid

end Thin
namespace Original

theorem bounded (i : ℕ) : BddAbove (types i) := by
  apply (Ordinal.bddAbove_of_small (s := Set.range Declared.Order.otp)).mono
  rintro _ ⟨A,_,rfl⟩
  exact ⟨A,rfl⟩

theorem rank_le {A : Declared.Order} (p : proves i A) : A.otp ≤ pto i :=
  le_csSup (bounded i) ⟨A,p,rfl⟩

theorem lower_shift (k : ℕ) (bld : ∀ r, BuildRows k r) (l : BuildListings k) :
    b (k+1) ≤ pto (k+1) := by
  apply (fixed_fair_lub k).2
  rintro _ ⟨r,rfl⟩
  obtain ⟨P,h,u⟩ := Reduct.lower (BuildRows.proof (k:=k) (r:=r) (bld r) l)
  exact u.trans ((Declared.full_le P).trans
    (rank_le ((proves_iff _ _).mpr (Declared.accepts P h))))

theorem cofinal (bld : ∀ k r, BuildRows (k+1) r) (l : ∀ k, BuildListings (k+1)) :
    omegaType ≤ ⨆ i, pto i := by
  apply (seeds_cofinal 2).2
  rintro _ ⟨i,rfl⟩
  exact (lower_shift (i+1) (bld i) (l i)).trans (le_ciSup Ordinal.bddAbove_of_small _)

theorem sup_of_spectra (low : omegaType ≤ ⨆ i, pto i)
    (high : ∀ i A, proves i A → A.otp ≤ omegaType) :
    (⨆ i, pto i) = omegaType := by
  refine le_antisymm (ciSup_le fun i => csSup_le' ?_) low
  rintro _ ⟨A,p,rfl⟩
  exact high i A p

#print axioms bounded
#print axioms lower_shift
#print axioms cofinal
#print axioms sup_of_spectra
end Original
end OmegaY.PTO.Gap
