import OneYTruth.BareGap.Comprehension
import OneYTruth.BareGap.First
import OneYTruth.BareGap.Axioms
import OneYTruth.BareGap.Lower
import OneYTruth.OmegaPTO.Final

/-! Compilation to a static challenge machine and the first integer point. -/
namespace OmegaY.PTO.Gap.Comp.Static
open Aux Function OmegaY.Keys
variable {D n i j k : ℕ} {X : Type} [LinearOrder X]
namespace Stage
variable {T : Stage D X} {w u z : T.State} {c x y : X} {f g : X → X}

open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Aux.Joint
def initial (T : Stage D X) (x : ℕ) : T.State where
  b := T.W.E
  points := {T.W.p,T.sep}
  ord := ∅
  slot := fun _ _ => T.W.p
  tickets := {x}
  middle := by simp
  below := by
    intro a h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact T.W.lt
    · exact T.first.trans T.W.lt
  first := by simp
  inside := by simp
  active := by simp
  high := by simp
  across := by simp


theorem initial_pay (T : Stage D X) (x n : ℕ) : T.Pay (T.initial x) (top D+1) n :=
  .inr ⟨T.W.p,⟨⟨T.first,by simp [initial]⟩,by simp [initial]⟩,T.W.initial _ (by omega)⟩

variable [WellFoundedLT X]

theorem supplies (T : Stage D X) (p : F 0 0 0) (h : p ∈ baseTheory 0 0 0)
    (_sz : p.shape.depth ≤ T.rules.cap) : T.data.supplies p := by
  change BaseAx p at h
  cases h with
  | law h => exact laws T.engine h
  | arithmetic h => exact T.engine.arithmetic h
  | natInd => exact Engine.natInd (N:=T.engine)
  | comprehension i j p h => exact T.comprehension i j p h

theorem start (T : Stage D X) (Q : Presentation) (eq : T.P = Q.lt)
    (c : T.data.contradiction (Aux.target Q)) (x : ℕ) : Answer Q.lt T.W.E {x} := by
  have b := T.comprehension 0 1 (F.atom (.mem 0 0)).neg (by
    simp [F.neg,F.bot,F.free,Atom.used])
  let N : Engine T.data Q.lt := eq ▸ T.engine
  obtain ⟨n,a⟩ := Engine.target N b c
  obtain ⟨u,f,z,step⟩ := spawn (Nat.succ_pos (top D)) (T.initial_pay x (n+1))
  let v : Store 0 0 0 X := ⟨fun _ => 0,fun _ => .outside,fun _ => z⟩
  have ok : Ready u u.b v := by
    intro s i
    cases s with
    | num | set => trivial
    | ord => exact ⟨step.new,u.below _ (World.ordinal step.new).mem⟩
  have tk : N.ticket u x := by
    have h : T.engine.ticket u x := by
      change x ∈ u.tickets
      rw [← step.eq]
      exact Set.mem_singleton _
    have transfer (P : ℕ → ℕ → Prop) (e : T.P = P) :
        (show Engine T.data P from e ▸ T.engine).ticket u x := by
      cases e
      exact h
    exact transfer _ eq
  rw [← eq]
  exact step.raise (a _ v x step.pay ok tk)


theorem compile (Q : Presentation) (d : Refute (baseTheory 0 0 0) (Aux.target Q)) :
    ∃ r, Challenge.Realizes 0 r Q.lt := by
  obtain ⟨k,b⟩ := Meter.tableau d
  let D := max k 50
  refine ⟨top D+3,?_⟩
  intro X o wf W s
  obtain ⟨a,_,l,_,_⟩ := Allocation.fresh (W.initial 1 (by omega))
    (.inl (show 0 < 1 by decide)) (W.initial 0 (by omega))
    (support ∅) (by simp)
  let T : Stage D X := ⟨W,s,a,l,le_max_right _ _,Q.lt⟩
  have c := b T.rules (le_max_left _ _) T.supplies
  exact ⟨_,⟨machine Q.lt W.E (T.start Q rfl c)⟩⟩

#print axioms compile
end Stage
end OmegaY.PTO.Gap.Comp.Static


namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback
open Aux

theorem one_strict {Q : Declared.Order} (p : proves (plus 1) Q) :
    Q.otp < seedRank 2 := by
  obtain ⟨r,h⟩ := Comp.Static.Stage.compile Q.full (one_refute p)
  letI := Q.full.wo
  exact (Q.bound.trans_lt (Gap.Challenge.program h)).trans_eq Final.bottom

theorem first_exact : pto (minus 1) = seedRank 2 ∧ pto (plus 1) = seedRank 2 := by
  have up : pto (plus 1) ≤ seedRank 2 := pto_le fun _ p => (one_strict p).le
  have l := local_lower (show 0 < 1 by decide)
  exact ⟨le_antisymm ((sandwich 1).trans up) l,le_antisymm up (l.trans (sandwich 1))⟩

#print axioms one_strict
#print axioms first_exact
end OmegaY.PTO.Gap.Thin.Bare
