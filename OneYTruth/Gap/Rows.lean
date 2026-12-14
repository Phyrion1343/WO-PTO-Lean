import OneYTruth.Gap.EdgeCode

/-!
# Reading a represented reflection table on a closed old segment

For each endpoint, only a bounded formula for the *query* on the
reflection table is needed. Both real objects, the finite number
coordinates and the interpretation of the numerical symbols are outputs.
Tuple coding still concerns all internal lengths. The mixed induction
hypothesis is explicit, including for nonstandard number domains.
-/
namespace OmegaY.PTO.Gap.Thin.Rows
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct InternalHull Enumeration
open _root_.OmegaY.PTO.Gap.Thin.Canonical

variable {U : Type} {V : ℕ → U → U → Prop} {k r i : ℕ} {exhaust : Bool}
    {H : HeadData V} {A : Raw (Tests V)}

section Fixed
variable [LinearOrder (Num V)] {E : Axis H}
    {S : InternalHull.Syntax (Num V) (Axis H) k (r+1)}
    {R : InternalHull.Rel k (r+1) (Axis H)}

def demand (h : KeyDecode.Numbers A) (R : InternalHull.Rel k (r+1) (Axis H))
    (e : Num V ≃ Set.Iic E) (j q x y : Num V) : Prop :=
  ∃ t : j < Sentence.num A (r+1),
    R (InternalHull.Price ((h.slots (r+1)).symm ⟨j,t⟩)
      (toLex fun i : Fin k => h.coord e (A.lookup (A.pair q (Sentence.num A i.val)))))
      (e x).val (e y).val

structure Arrays (h : KeyDecode.Numbers A)
    (S : InternalHull.Syntax (Num V) (Axis H) k (r+1))
    (R : InternalHull.Rel k (r+1) (Axis H)) (e : Num V ≃ Set.Iic E) : Prop where
  test : EdgeCode.Bounded H (demand h R e)
  tuple : ∀ n v, S.tuples n (fun i => (e (A.lookup (A.pair v i.val))).val)
  encode : ∀ n (f : Tuple n (Axis H)), S.tuples n f → Low f E →
    ∃ v, ∀ i : Ix n, (e (A.lookup (A.pair v i.val))).val = f i
  separate : ∀ n (f : Tuple n (Axis H)), S.tuples n f → StrictMono f →
    ∀ b, b ≤ E → Low f b → ∀ p : Profile k (r+1) (Axis H), S.diagrams n (table R b p f)

theorem readback (P : Projections V) (h : KeyDecode.Numbers A)
    {e : Num V ≃ Set.Iic E} {l : U}
    (ord : ∀ i j, Sentence.decode (Tests V) (Reduct.read V l) i j ↔ (e i).val < (e j).val)
    (B : Arrays h S R e) :
    ∃ t : U, RealObj V t ∧ ∃ D : Sentence.Data (Sentence.language (Tests V) k (r+1)
      (Reduct.read V l) (Reduct.read V t)), ∃ d : Reading S R D E, d.e = e := by
  obtain ⟨t,m,c⟩ := EdgeCode.encode A P B.test
  exact ⟨t,m,_,h.reading k (r+1) _ _ e ord S R c B.tuple B.encode B.separate,rfl⟩

end Fixed

/-- The relation, the search data and the bounded tests must all refer
to one and the same internal syntax and reflection table. -/
structure Series (H : HeadData V) (A : Raw (Tests V))
    (h : letI := numOrder H; KeyDecode.Numbers A) (k r : ℕ) where
  S : letI := numOrder H; InternalHull.Syntax (Num V) (Axis H) k (r+1)
  R : InternalHull.Rel k (r+1) (Axis H)
  search : letI := numOrder H; Chart.Searches (chart H) S R
  arrays : letI := numOrder H
           ∀ E, γ H < E → E < a H → ∀ (g : Old V) (e : Num V ≃ Set.Iic E),
             Lists H g.val e → Arrays h S R e

theorem input (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (B : Series H A h k r) : Nonempty (Input H k r) := by
  letI := numOrder H
  obtain ⟨P⟩ := EdgeCode.projections F A h.zero h.succ law mix
  refine ⟨P,B.S,B.R,B.search,?_⟩
  intro E lo hi g e l list _ ord
  exact readback P h ord (B.arrays E lo hi g e list)

def Realization (exhaust : Bool) (i k r : ℕ) : Prop :=
  ∀ {U : Type} [Nonempty U] (V : ℕ → U → U → Prop), Frame V (fun _ => True) →
    ∀ M : Model exhaust i V, letI := numOrder M.toHeadData
    ∀ (A : Raw (Tests V)) (h : KeyDecode.Numbers A), PA.PairLaw A (PA.numbers A) →
      NatPlus.Mixed M.toHeadData A ∧ Nonempty (Series M.toHeadData A h k r)

theorem build (b : Realization exhaust i k r) : Build exhaust i k r := by
  intro U _ V F M
  let H := M.toHeadData
  letI := numOrder H
  letI := F.sorts.num
  obtain ⟨A,_,z,s,p,l⟩ := F.aca.pa
  let h : KeyDecode.Numbers A := ⟨fun i j => (F.order i j).symm,z,s,p⟩
  obtain ⟨m,⟨B⟩⟩ := b V F M A h l
  exact input F h l m B

theorem original (rows : ∀ n r, Realization true n (n+1) r)
    (compile : ∀ n, Stages.Upper outer (theory true n) (n+2)) :
    (∀ n, b (n+2) ≤ woPTO outer (theory true n) ∧
      woPTO outer (theory true n) ≤ b (n+3) ∧
      woPTO outer (theory true n) < omegaType) ∧
      (⨆ n, woPTO outer (theory true n)) = omegaType :=
  Enumeration.original (fun n r => build (rows n r)) compile

#print axioms readback
#print axioms input
#print axioms build
#print axioms original

end OmegaY.PTO.Gap.Thin.Rows
