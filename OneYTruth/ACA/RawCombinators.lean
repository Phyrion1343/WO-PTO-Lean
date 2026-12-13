import OneYTruth.ACA.RawCode
import OneYTruth.ACA.RawModel

namespace OneY.PairPTO.ACA.RawModel
open Calibration Geo Raw
open Nat.Partrec (Code)

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (R : RawModel W)

def one := R.S R.zero

theorem one_ne_zero : R.one ≠ R.zero := by
  rw [one,R.s]
  exact (R.M.lt_next _).ne'

theorem succ_injective : Function.Injective R.S := by
  rw [R.s]
  intro a b e
  apply le_antisymm
  · exact R.M.lt_next_iff.mp ((R.M.lt_next a).trans_eq e)
  · exact R.M.lt_next_iff.mp ((R.M.lt_next b).trans_eq e.symm)

theorem cases_num (x : N) : x = R.zero ∨ ∃ i, x = R.S i := by
  rw [R.s,R.z]
  by_contra h
  have no : ∀ y, y ≠ x := R.M.ind (R.M.idFn.eq (R.M.K x)).neg
    (fun e => h (.inl e.symm)) (fun i _ e => h (.inr ⟨i,e.symm⟩))
  exact no x rfl

variable {c d : Code} {z x y u v : N}

theorem run_iff (h : R.run c x u) : R.run c x v ↔ v = u :=
  ⟨fun a => R.functional _ _ _ _ a h,fun e => e.symm ▸ h⟩

theorem comp_eval (h : R.run d x u) : R.run (.comp c d) x y ↔ R.run c u y := by
  rw [R.comp_eq]
  exact ⟨fun ⟨_,a,b⟩ => R.functional _ _ _ _ a h ▸ b,fun b => ⟨u,h,b⟩⟩

theorem pair_eval (h : R.run c x u) (g : R.run d x v) :
    R.run (.pair c d) x (R.pair u v) :=
  (R.pair_eq _ _ _ _).mpr ⟨_,_,h,g,rfl⟩

theorem left_eval (a b : N) : R.run .left (R.pair a b) a :=
  (R.left_eq _ _).mpr (R.left_pair a b).symm

theorem right_eval (a b : N) : R.run .right (R.pair a b) b :=
  (R.right_eq _ _).mpr (R.right_pair a b).symm

theorem zero_eval (a : N) : R.run .zero a R.zero := (R.zero_eq _ _).mpr rfl

theorem one_eval (a : N) : R.run (.const 1) a R.one :=
  (R.comp_eq .succ .zero _ _).mpr ⟨_,R.zero_eval _,(R.succ_eq _ _).mpr rfl⟩

private theorem atZero_run (h : R.run c x u) :
    (R.run (atZero c) x R.zero ∨ R.run (atZero c) x R.one) ∧
      (R.run (atZero c) x R.one ↔ u = R.zero) := by
  rcases R.cases_num u with rfl | ⟨i,rfl⟩
  · have ok : R.run (atZero c) x R.one := by
      rw [atZero,R.comp_eval (R.pair_eval (R.zero_eval x) h),R.prec_zero]
      exact R.one_eval _
    exact ⟨.inr ok,iff_of_true ok rfl⟩
  · have ok : R.run (atZero c) x R.zero := by
      rw [atZero,R.comp_eval (R.pair_eval (R.zero_eval x) h),R.prec_succ]
      obtain ⟨v,g⟩ := R.total (.prec (.const 1) .zero)
        ⟨NoSearch.const 1,trivial⟩ (R.pair R.zero i)
      exact ⟨v,g,R.zero_eval _⟩
    have ne : R.S i ≠ R.zero := by
      rw [R.s,R.z]
      exact ne_of_gt (lt_of_le_of_lt (R.M.zero i) (R.M.lt_next i))
    exact ⟨.inl ok,iff_of_false (fun e => R.one_ne_zero ((R.run_iff ok).mp e)) ne⟩

private theorem bit_run (h : R.run c x u) :
    (R.run (bit c) x R.zero ∨ R.run (bit c) x R.one) ∧
      (R.run (bit c) x R.one ↔ u = R.one) := by
  rcases R.cases_num u with rfl | ⟨i,rfl⟩
  · have ok : R.run (bit c) x R.zero := by
      rw [bit,R.comp_eval (R.pair_eval (R.zero_eval x) h),R.prec_zero]
      exact R.zero_eval _
    exact ⟨.inl ok,iff_of_false (fun e => R.one_ne_zero ((R.run_iff ok).mp e)) R.one_ne_zero.symm⟩
  · obtain ⟨v,g⟩ := R.total (.prec .zero (atZero (.comp .left .right)))
      ⟨trivial,atZero_noSearch ⟨trivial,trivial⟩⟩ (R.pair R.zero i)
    have e (y : N) : R.run (bit c) x y ↔
        R.run (atZero (.comp .left .right)) (R.pair R.zero (R.pair i v)) y := by
      rw [bit,R.comp_eval (R.pair_eval (R.zero_eval x) h),R.prec_succ]
      exact ⟨fun ⟨_,a,b⟩ => R.functional _ _ _ _ a g ▸ b,fun b => ⟨v,g,b⟩⟩
    have a := R.atZero_run ((R.comp_eval (R.right_eval R.zero (R.pair i v))).mpr
      (R.left_eval i v))
    rw [e,e]
    exact ⟨a.1,a.2.trans R.succ_injective.eq_iff.symm⟩

theorem bit_output (c : Code) (hc : NoSearch c) (x : N) :
    R.run (bit c) x R.zero ∨ R.run (bit c) x R.one := by
  obtain ⟨_,v⟩ := R.total c hc x
  exact (R.bit_run v).1

theorem bit_iff (c : Code) (hc : NoSearch c) (x : N) :
    R.run (bit c) x R.one ↔ R.run c x R.one := by
  obtain ⟨_,v⟩ := R.total c hc x
  exact (R.bit_run v).2.trans (eq_comm.trans (R.run_iff v).symm)

theorem neg_iff (c : Code) (hc : NoSearch c) (x : N) :
    R.run (neg c) x R.one ↔ ¬ R.run c x R.one := by
  rw [← R.bit_iff c hc]
  rcases R.bit_output c hc x with v | v
  · exact (R.atZero_run v).2.trans
      (iff_of_true rfl (fun e => R.one_ne_zero ((R.run_iff v).mp e)))
  · exact (R.atZero_run v).2.trans (iff_of_false R.one_ne_zero (not_not.mpr v))

theorem con_iff (c d : Code) (hc : NoSearch c) (hd : NoSearch d) (x : N) :
    R.run (con c d) x R.one ↔ R.run c x R.one ∧ R.run d x R.one := by
  obtain ⟨u,h⟩ := R.total d hd x
  rw [← R.bit_iff c hc,R.run_iff h]
  rcases R.bit_output c hc x with g | g
  · rw [con,R.comp_eval (R.pair_eval h g),R.prec_zero,R.zero_eq,R.run_iff g]
    simp only [R.one_ne_zero,false_and]
  · rw [con,R.comp_eval (R.pair_eval h g),R.run_iff g]
    unfold one
    rw [R.prec_succ]
    simp only [R.prec_zero,R.zero_eq,R.left_eq,R.left_pair,exists_eq_left,true_and]


theorem lt_iff (c d : Code) (hc : NoSearch c) (hd : NoSearch d) (x : N) :
    R.run (Raw.lt c d) x R.one ↔ ∃ u v, R.run c x u ∧ R.run d x v ∧ u < v := by
  obtain ⟨u,h⟩ := R.total c hc x
  obtain ⟨v,g⟩ := R.total d hd x
  have lt : R.run NatOrder.program (R.pair u v) R.one ↔ u < v := by
    have a := (R.test NatOrder.program u v).symm
    rw [← show lessIndex = indexOf NatOrder.program from rfl,R.less] at a
    exact a
  rw [Raw.lt,R.comp_eval (R.pair_eval h g),lt]
  simp only [R.run_iff h,R.run_iff g]
  exact ⟨fun e => ⟨_,_,rfl,rfl,e⟩,fun ⟨_,_,rfl,rfl,e⟩ => e⟩

theorem eq_iff (c d : Code) (hc : NoSearch c) (hd : NoSearch d) (x : N) :
    R.run (Raw.eq c d) x R.one ↔ ∃ v, R.run c x v ∧ R.run d x v := by
  obtain ⟨u,h⟩ := R.total c hc x
  obtain ⟨v,g⟩ := R.total d hd x
  rw [Raw.eq,R.con_iff _ _ (neg_noSearch (lt_noSearch hc hd)) (neg_noSearch (lt_noSearch hd hc)),
    R.neg_iff _ (lt_noSearch hc hd),R.neg_iff _ (lt_noSearch hd hc),
    R.lt_iff _ _ hc hd, R.lt_iff _ _ hd hc]
  simp only [R.run_iff h,R.run_iff g,exists_eq_left]
  constructor
  · rintro ⟨a,b⟩
    exact le_antisymm (le_of_not_gt (fun l => b ⟨_,_,rfl,rfl,l⟩))
      (le_of_not_gt (fun l => a ⟨_,_,rfl,rfl,l⟩))
  · rintro rfl
    constructor <;> rintro ⟨_,_,rfl,rfl,e⟩ <;> exact lt_irrefl _ e

private theorem allBound_step (hc : NoSearch c) (x n : N) :
    R.run (allBound c) (R.pair x (R.S n)) R.one ↔
    R.run (allBound c) (R.pair x n) R.one ∧ R.run c (R.pair x n) R.one := by
  have a (u : N) : R.run (Raw.extend c) (R.pair x (R.pair n u)) R.one ↔
      R.run c (R.pair x n) R.one :=
    R.comp_eval (R.pair_eval (R.left_eval _ _) ((R.comp_eval (R.right_eval _ _)).mpr
      (R.left_eval _ _)))
  have b (u : N) : R.run (.comp .right .right) (R.pair x (R.pair n u)) R.one ↔
      R.one = u := (R.comp_eval (R.right_eval x (R.pair n u))).trans
        (R.run_iff (R.right_eval n u))
  unfold allBound
  rw [R.prec_succ]
  simp only [R.con_iff _ _ (show NoSearch (.comp .right .right) from ⟨trivial,trivial⟩)
    (extend_noSearch hc),a,b]
  constructor
  · rintro ⟨u,h,e,f⟩
    exact ⟨e.symm ▸ h,f⟩
  · exact fun ⟨h,f⟩ => ⟨_,h,rfl,f⟩

theorem allBound_iff (c : Code) (hc : NoSearch c) (x n : N) :
    R.run (allBound c) (R.pair x n) R.one ↔
      ∀ i, i < n → R.run c (R.pair x i) R.one := by
  let l := fun i => R.run (allBound c) (R.pair x i) R.one
  let r := fun i => ∀ j, j < i → R.run c (R.pair x j) R.one
  have dl : Ad R.M l := by
    unfold l
    rw [R.p]
    exact R.run_def _ ((R.M.K x).pair R.M.idFn) (R.M.K R.one)
  have dr : Ad R.M r := by
    unfold r
    rw [R.p]
    exact R.M.all (p := fun i j => j < i → R.run c (R.M.pair x j) R.one)
      (fun f g => (g.lt f).imp (R.run_def _ ((R.M.K x).pair g) (R.M.K R.one)))
  have di : Ad R.M (fun i => l i ↔ r i) :=
    ((dl.imp dr).and (dr.imp dl)).of_eq fun _ => iff_iff_implies_and_implies.symm
  refine R.M.ind di ?_ ?_ n
  · refine iff_of_true ?_ (fun j h => False.elim (not_lt_of_ge (R.M.zero j) h))
    unfold l allBound
    rw [← R.z,R.prec_zero]
    exact R.one_eval _
  · intro i ih
    have g := R.allBound_step hc x i
    rw [R.s] at g
    exact g.trans ((and_congr_left' ih).trans
      ⟨fun ⟨u,v⟩ j h => (R.M.cleave h).elim (u j) (fun e => e.symm ▸ v),
        fun h => ⟨fun j hj => h j (hj.trans (R.M.lt_next i)),h i (R.M.lt_next i)⟩⟩)

theorem exBound_iff (c : Code) (hc : NoSearch c) (x n : N) :
    R.run (exBound c) (R.pair x n) R.one ↔
      ∃ i, i < n ∧ R.run c (R.pair x i) R.one := by
  rw [exBound,R.neg_iff _ (allBound_noSearch (neg_noSearch hc)),
    R.allBound_iff _ (neg_noSearch hc)]
  simp [R.neg_iff c hc]


end OneY.PairPTO.ACA.RawModel
#print axioms OneY.PairPTO.ACA.RawModel.exBound_iff
#print axioms OneY.PairPTO.ACA.RawModel.eq_iff
