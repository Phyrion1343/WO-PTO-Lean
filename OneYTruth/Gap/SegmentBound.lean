import OneYTruth.Gap.DiagramRows
import OneYTruth.Gap.HullClosure
import OneYTruth.Gap.Operational

/-! Reading back finite reflection diagrams from chains of listed cuts.
No term-language evaluator or extra separation assumption is needed.
The input is uniform in the model and has its internal number domain. -/
namespace OmegaY.PTO.Gap
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct InternalHull
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {i k r : ℕ}

namespace Thin

def Segments (H : HeadData V) (A : Raw (Tests V)) (k r : ℕ) : Prop :=
  letI := numOrder H
  ∃ (T : Fin (r+1) → U) (R : InternalHull.Rel k (r+1) (Axis H)),
    RowMatrix.Represents H A T R ∧
    InternalHull.Rows (DiagramCode.language H A k (r+1)) R (a H) ∧
    ∀ z, z < a H → Nonempty (HullClosure.Chain H (DiagramCode.Coded A) R z)

theorem Segments.read (M : Model true i V) (g : BareRun.Named M.toHeadData)
    {A : Raw (Tests V)} (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed M.toHeadData A)
    (s : Segments M.toHeadData A k r) : Reduct.Codes V k r := by
  letI := numOrder M.toHeadData
  obtain ⟨T,R,rep,rows,chains⟩ := s
  exact HullClosure.codes g.frame h law mix M.hc M.no rep rows chains
    (fun n f c _ b l _ p => DiagramCode.close g.frame h law mix rep n f c b l p)

def ListedCuts (i r : ℕ) : Prop :=
  ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop) (M : Model true i V),
    BareRun.Named M.toHeadData → letI := numOrder M.toHeadData
    ∀ (A : Raw (Tests V)), KeyDecode.Numbers A → PA.PairLaw A (PA.numbers A) →
      NatPlus.Mixed M.toHeadData A → A.run = BareRun.run M.toHeadData →
      Segments M.toHeadData A (i+1) r

theorem ListedCuts.proof (b : ListedCuts i r) :
    Derives outer (Defined.axioms true i) (tr (Sentence.scheme (i+1) r)) := by
  apply Defined.proof_iff.mpr
  intro U _ V M g
  obtain ⟨A,h,l,m,eq⟩ := g.arithmetic
  exact (Segments.read M g h l m (b V M g A h l m eq)).valid

end Thin

namespace Original

theorem witness (b : ListedCuts i r) :
    ∃ A, proves i A ∧ Ordinal.type (Fair.Lt (i+1) r) ≤ A.otp := by
  obtain ⟨P,h,l⟩ := Reduct.lower b.proof
  exact ⟨_,(proves_iff _ _).mpr (Declared.accepts P h),l.trans (Declared.full_le P)⟩

theorem from_cuts
    (low : ∀ i r, ListedCuts i r)
    (high : ∀ i A, proves i A → ∃ r, Challenge.Realizes (i+2) r A.full.lt) :
    (∀ i, b (i+2) ≤ pto i ∧ pto i ≤ b (i+3) ∧ pto i < omegaType) ∧
    (⨆ i, pto i) = omegaType := by
  have upper (i : ℕ) : b (i+3) ∈ upperBounds (types i) := by
    rintro _ ⟨A,p,rfl⟩
    obtain ⟨r,h⟩ := high i A p
    letI := A.full.wo
    exact (A.bound.trans_lt (Challenge.program h)).le
  have left (i : ℕ) : b (i+2) ≤ pto i := by
    apply (fixed_fair_lub (i+1)).2
    rintro _ ⟨r,rfl⟩
    obtain ⟨A,p,l⟩ := witness (low i r)
    exact l.trans (le_csSup ⟨_,upper i⟩ ⟨A,p,rfl⟩)
  have right (i : ℕ) : pto i ≤ b (i+3) := csSup_le' (upper i)
  have lt (i : ℕ) := (right i).trans_lt (rho_lt (root _))
  refine ⟨fun i => ⟨left i,right i,lt i⟩,?_⟩
  have lub : IsLUB (Set.range pto) omegaType := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact (lt i).le
    · intro x hx
      apply (seeds_cofinal 2).2
      rintro _ ⟨i,rfl⟩
      exact (left i).trans (hx ⟨i,rfl⟩)
  exact lub.ciSup_eq

#print axioms Segments.read
#print axioms witness
#print axioms from_cuts
end Original
end OmegaY.PTO.Gap
