import OneYTruth.Gap.AuxRankTree
import OneYTruth.Gap.HeadStage
import OneYTruth.Gap.SetTreeBackground
import OneYTruth.Gap.AuxTransfer

/-! The clock from the actual rank equation of the auxiliary language.
It maps a nonstandard depth and an internal block number by the same
rule as every other index. -/
namespace OmegaY.PTO.Gap.Aux.Ranking
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}
  {B : Frame (K+1) (r+1) (m+1) N R O} {S : Signature (K+1) (r+1) (m+1)}

open Thin Reduct Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
variable [LinearOrder O] {U : Type} {V : ℕ → U → U → Prop}
  {A : SetTree.Arithmetic B.test B.sets}
  (h : Good B S) (first : S.body 0 = body (K+1) r m) (d : O)
  (j : Old V → SetTree.Obj A)
  (inc : ∀ x y, Mem (part V) x y → SetTree.mem (j x) (j y))

noncomputable def image (H : HeadData V) (x : HeadClock.O H) :=
  rank h first d (j (HeadClock.obj H x))

noncomputable def clock (H : HeadData V) (x : HeadClock.Phase H K) :=
  HeadClock.tick H (image h first d j H) (HeadClock.compressed H x)

include inc
theorem order (H : HeadData V) : StrictMono (image h first d j H) :=
  fun _ _ l => descend h first d (inc _ _ ((HeadClock.lt_iff H _ _).mp l))

theorem legal (H : HeadData V) (x : HeadClock.Phase H K) :
    Monotone (ofLex (clock h first d j H x)) :=
  HeadClock.tick_legal H (order h first d j inc H) _

theorem strict (H : HeadData V) :
    letI := numOrder H
    StrictMono (clock h first d j H) := by
  letI := numOrder H
  exact (HeadClock.tick_strict H (order h first d j inc H)).comp (HeadClock.compressed_strict H)

theorem recursion {Z : Type} (H : HeadData V)
    (F : HeadClock.Phase H K → Z → (HeadClock.Phase H K → Z → Prop) → Prop)
    (J : Lex (Fin (K+2) → O) → Z → Prop)
    (sol : ∀ v z, Monotone (ofLex v) →
      (J v z ↔ translate (clock h first d j H) F v z (prev J v))) :
    letI := numOrder H
    ∀ v z, J (clock h first d j H v) z ↔ F v z (prev (fun t => J (clock h first d j H t)) v) := by
  letI := numOrder H
  exact pullback (strict h first d j inc H) F J (fun v z => sol _ z (legal h first d j inc H v))

omit inc [LinearOrder O] in
theorem placement {H : HeadData V} (A : SetTree.Arithmetic B.test B.sets)
    (e : N ≃ Num V)
    (g : Readback.Inclusion (HeadBackground.inner H e) (SetTree.background A))
    (agree : ∀ t x y, Eliminate.relation H t (e x) (e y) ↔ B.test t x y) :
    Nonempty (RankTransfer.Placement H B.test B.sets) :=
  ⟨RankTransfer.via H e _ g agree (SetTree.source A)⟩

#print axioms strict
#print axioms recursion
#print axioms placement
end OmegaY.PTO.Gap.Aux.Ranking
