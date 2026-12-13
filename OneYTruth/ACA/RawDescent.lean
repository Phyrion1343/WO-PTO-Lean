import OneYTruth.ACA.RawKB
import OneYTruth.ACA.RawInstance
import OneYTruth.ACA.GuardRank

/-! Combine any primitive-recursive guard with a descending chain.
The digit at position i pairs the descending value and the guard value.
An internally definable infinite path therefore gives a definable
descent together with an internally definable path through the guard. -/
namespace OneY.PairPTO.ACA.Raw
open Calibration Geo
open Nat.Partrec (Code)
open scoped Classical

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}

def active (A : Presentation) (P : Pred) (R : RawModel W) (x : N) :=
  P R x ∧ descent A R x

def compare (A : Presentation) (P : Pred) (R : RawModel W) :=
  GuardKB.Lt (active A P R) (len R) (digit R)

def guarded (P : Pred) (R : RawModel W) : Prop :=
  ∃ g, Fn R.M g ∧ ∀ k, ∃ x, P R x ∧ k ≤ len R x ∧ ∀ i, i < k → R.right (digit R x i) = g i

variable (A : Presentation) {P : Pred}

theorem active_pr (hA : NoSearch A.index) (p : PRPred P) : PRPred (active A P) :=
  p.and (descent_pr A hA)

theorem compare_code (hA : NoSearch A.index) (p : PRPred P) :
    ∃ c : Code, NoSearch c ∧ (∀ x y, c.eval (Nat.pair x y) =
      Part.some (if compare A P RawModel.standardModel x y then 1 else 0)) ∧
      ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
        (R : RawModel W), W (indexOf c) = compare A P R := by
  obtain ⟨d,h,r⟩ := kb_pr (active_pr A hA p)
  have good {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (R : RawModel W) (x y : N) :
      R.run (bit d) (R.pair x y) R.one ↔ compare A P R x y := by
    simp only [R.bit_iff d h,r,R.left_pair,R.right_pair,compare]
  refine ⟨bit d,bit_noSearch h,?_,fun R => funext fun x => funext fun y =>
    propext ((R.test _ _ _).trans (good R x y))⟩
  intro x y
  let R := RawModel.standardModel
  apply Part.eq_some_iff.mpr
  split
  · next e => exact (good R _ _).mpr e
  · next e => exact (R.bit_output d h (R.pair x y)).resolve_right (mt (good R x y).mp e)

theorem compare_contains
    (full : ∃ g : Nat → Nat, ∀ x, (∀ i, i < len RawModel.standardModel x →
      RawModel.standardModel.right (digit RawModel.standardModel x i) = g i) →
      P RawModel.standardModel x) :
    GuardKB.Contains A (active A P RawModel.standardModel)
      (len RawModel.standardModel) (digit RawModel.standardModel) := by
  let R := RawModel.standardModel
  obtain ⟨g,ok⟩ := full
  refine ⟨fun i a => R.pair a (g i),fun k t dec => ?_⟩
  let f := fun i => R.pair (t i) (g i)
  obtain ⟨z,code⟩ := R.M.collect (f := f) trivial k
  let x := R.pair k z
  have length : len R x = k := R.left_pair k z
  have get (i) (hi : i < k) : digit R x i = R.pair (t i) (g i) := by
    rw [digit,show R.right x = z from R.right_pair k z,R.get]
    exact code i hi
  refine ⟨x,⟨ok x ?_,?_⟩,length,get⟩
  · intro i hi
    change i < len R x at hi
    rw [length] at hi
    change R.right (digit R x i) = g i
    rw [get i hi,R.right_pair]
  · intro i hi
    change i+1 < len R x at hi
    rw [length] at hi
    change standard (indexOf A.index) (R.left (digit R x (i+1))) (R.left (digit R x i))
    rw [get _ hi,get _ (by omega),R.left_pair,R.left_pair,standard_order]
    exact dec i hi

theorem compare_no_path (R : RawModel W)
    (sound : guarded P R → TI R.M (W (indexOf A.index))) :
    ¬∃ g, Fn R.M g ∧ ∀ k, ∃ x, active A P R x ∧ k ≤ len R x ∧
      ∀ i, i < k → digit R x i = g i := by
  rintro ⟨g,dg,all⟩
  have dr : Fn R.M R.right := by rw [R.fr]; exact R.M.right_fn
  have dl : Fn R.M R.left := by rw [R.fl]; exact R.M.left_fn
  have good : guarded P R := by
    refine ⟨_,dr.comp dg,fun k => ?_⟩
    obtain ⟨x,h,le,eq⟩ := all k
    exact ⟨x,h.1,le,fun i hi => congrArg R.right (eq i hi)⟩
  apply (sound good).wo
  refine ⟨_,dl.comp dg,fun i => ?_⟩
  obtain ⟨x,h,le,eq⟩ := all (R.M.S (R.M.S i))
  have a := R.M.lt_next (R.M.S i)
  have e := h.2 i (by rw [R.s]; exact lt_of_lt_of_le a le)
  rw [R.s,eq _ a,eq _ (lt_trans (R.M.lt_next i) a)] at e
  exact e

theorem admissible (R : RawModel W) (p : PRPred P) : Ad R.M (P R) := by
  obtain ⟨c,_,h⟩ := p
  exact (R.run_def c R.M.idFn (R.M.K R.one)).of_eq (h R)

theorem len_fn (R : RawModel W) : Fn R.M (len R) := by
  rw [show len R = R.M.left from R.fl]
  exact R.M.left_fn

theorem digit_fn (R : RawModel W) {f g} (u : Fn R.M f) (v : Fn R.M g) :
    Fn R.M (fun i => digit R (f i) (g i)) := by
  simp only [digit,R.get,R.fr]
  exact (Fn.comp (M := R.M) R.M.right_fn u).idx v

end OneY.PairPTO.ACA.Raw
