import OneYTruth.ACA.RawPR
import OneYTruth.ACA.GuardKB

/-! Uniform primitive recursive tests for the guarded KB construction. -/
namespace OneY.PairPTO.ACA.Raw
open Calibration
open Nat.Partrec (Code)

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}

def len (R : RawModel W) (x : N) := R.left x
def digit (R : RawModel W) (x i : N) := R.lookup (R.pair (R.right x) i)

def descent (A : Presentation) (R : RawModel W) (x : N) : Prop :=
  ∀ i, R.S i < len R x →
    W (indexOf A.index) (R.left (digit R x (R.S i))) (R.left (digit R x i))

variable {f g : Func} {P : Pred}
theorem PR.len (a : PR f) : PR (fun R x => Raw.len R (f R x)) := a.left

theorem PR.digit (a : PR f) (b : PR g) :
    PR (fun R x => Raw.digit R (f R x) (g R x)) := (a.right.pair b).lookup

theorem PR.rel (a : PR f) (b : PR g) {c : Code} (h : NoSearch c) :
    PRPred (fun {_} _ _ {W} R x => W (indexOf c) (f R x) (g R x)) := by
  obtain ⟨d,k,u⟩ := a.pair b
  refine ⟨.comp c d,⟨h,k⟩,?_⟩
  intro N l z W R x
  rw [R.comp_eval (u R x)]
  exact (R.test _ _ _).symm

theorem descent_pr (A : Presentation) (h : NoSearch A.index) : PRPred (descent A) := by
  have a := PR.id.left
  have i := PR.id.right
  have rel := (a.digit i.succ).left.rel (a.digit i).left h
  refine (((i.succ.lt a.len).imp rel).allBound PR.id.len).of_iff ?_
  intro N l z W R x
  simp only [R.left_pair,R.right_pair,descent]
  constructor
  · intro t j hj
    have jl : j < R.S j := by rw [R.s]; exact R.M.lt_next _
    exact t j (jl.trans hj) hj
  · exact fun t j _ => t j

private theorem agree_pr (a : PR f) (b : PR g) {r : Func} (h : PR r) :
    PRPred (fun R x => ∀ i, i < r R x → digit R (f R x) i = digit R (g R x) i) := by
  refine ((((a.comp PR.id.left).digit PR.id.right).eq
    ((b.comp PR.id.left).digit PR.id.right)).allBound h).of_iff ?_
  intro N l z W R x
  simp only [R.left_pair,R.right_pair]

theorem kb_pr (h : PRPred P) :
    PRPred (fun R x => Geo.GuardKB.Lt (P R) (len R) (digit R) (R.left x) (R.right x)) := by
  have x := PR.id.left
  have y := PR.id.right
  have k := PR.id.right
  have a := PR.id.left.left
  have b := PR.id.left.right
  have diff := ((k.lt b.len).and ((agree_pr a b k).and
    ((a.digit k).lt (b.digit k)))).exBound x.len
  have cmp := (agree_pr x y y.len).and ((y.len.lt x.len).or
    ((x.len.eq y.len).and (x.lt y)))
  have vx := h.pre x
  have vy := h.pre y
  refine ((vx.neg.and (vy.or (x.lt y))).or (vx.and (vy.and (diff.or cmp)))).of_iff ?_
  intro N l z W R t
  simp only [Geo.GuardKB.Lt,R.left_pair,R.right_pair]

end OneY.PairPTO.ACA.Raw
#print axioms OneY.PairPTO.ACA.Raw.kb_pr
#print axioms OneY.PairPTO.ACA.Raw.descent_pr

