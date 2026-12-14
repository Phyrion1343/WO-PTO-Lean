import OneYTruth.Gap.ScriptTime

/-! Pulling the actual joint recursion back to the old objects. The
equation is needed only at a legal time and in the range of the copy. -/
namespace OmegaY.PTO.Gap.Aux.Script
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct Uniform HeadClock.OldDef HeadClock.OldDef.Hist
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)

variable {K : ℕ} {N R O : Type} [LinearOrder O]
  {C : Frame (K+1) 2 1 N R O} {D : SetTree.Arithmetic C.test C.sets}
  {q : Form (K+1)} {F : Body K} {B : Base}

theorem Timed.solution (a : Timed F q) (g : Good C (laws q)) (d : O)
    (j : Obj B → SetTree.Obj D) (l : Injective j)
    (m : ∀ x y, SetTree.mem (j x) (j y) ↔ Mem (part B.V) x y)
    (c : ∀ x, SetTree.Build.L x ↔ ∃ y, j y = x) :
    letI := numOrder B.H
    let U := fun i z => Joint.row C d (clock g d j B.H i) (j z)
    ∀ i z, U i z ↔ F B i z (prev U i) := by
  letI := numOrder B.H
  let v := clock g d j B.H
  let s := Ranking.rank g (first q) d (A:=D)
  have inc := fun x y => (m x y).mpr
  have lt : StrictMono v := Ranking.strict g (first q) d j inc B.H
  have inj : Injective (fun p : At K B => s ∘ j ∘ mark B p) :=
    fun _ _ e => lt.injective (congrArg toLex e)
  intro U i z
  have f := a (ρ:=s) (J:=prev (Joint.row C d) (v i)) l m c inj i z
  have e : (fun y x => prev (Joint.row C d) (v i) (v y) (j x)) = prev U i :=
    funext fun _ => funext fun _ => propext (and_congr lt.lt_iff_lt Iff.rfl)
  rw [← e]
  exact (equation g (v i) (j z) d).trans
    ((and_iff_right (Ranking.legal g (first q) d j inc B.H i)).trans f)

#print axioms Timed.solution
end OmegaY.PTO.Gap.Aux.Script
