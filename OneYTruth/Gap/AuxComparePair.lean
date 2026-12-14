import OneYTruth.Gap.AuxCompare

/-! Internal arithmetic agrees on the two sides of the inclusion.
The required induction sets are obtained from both interpretations. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

open Nat.Partrec (Code)
namespace Compare

variable {M : Type} {W : ℕ → M → M → Prop}
  {Γ : Ctx N R O X} {u v w : X → N}

namespace Other
variable (C : Other B W) (A : SetTree.Arithmetic B.test B.sets)
  [Nonempty N] [Nonempty O] [LinearOrder O] (h : Good B S)
include h

theorem add (x i : N) :
    C.e ((PA.numbers A.raw).plus x i) = (PA.numbers C.raw).plus (C.e x) (C.e i) := by
  have d : B.sets (fun j => C.e ((PA.numbers A.raw).plus x j) =
      (PA.numbers C.raw).plus (C.e x) (C.e j)) := by
    convert C.both A h PA.add x using 1
    funext j
    apply propext
    constructor
    · intro e y v
      obtain rfl := A.raw.functional _ _ _ _ v ((PA.numbers A.raw).add_eval x j)
      rw [e]
      exact (PA.numbers C.raw).add_eval _ _
    intro l
    exact C.raw.functional _ _ _ _ (l _ ((PA.numbers A.raw).add_eval x j))
      ((PA.numbers C.raw).add_eval _ _)
  refine A.nat_induct _ d ?_ i
  intro j ih
  rcases A.pred j with rfl|⟨n,rfl⟩
  · rw [C.zero_eq A,PA.Arithmetic.add_zero,PA.Arithmetic.add_zero]
  rw [PA.Arithmetic.add_step,C.succ_eq A,C.succ_eq A,PA.Arithmetic.add_step,ih n (A.lt_succ _)]

theorem mul (x i : N) :
    C.e ((PA.numbers A.raw).times x i) = (PA.numbers C.raw).times (C.e x) (C.e i) := by
  have d : B.sets (fun j => C.e ((PA.numbers A.raw).times x j) =
      (PA.numbers C.raw).times (C.e x) (C.e j)) := by
    convert C.both A h PA.mul x using 1
    funext j
    apply propext
    constructor
    · intro e y v
      obtain rfl := A.raw.functional _ _ _ _ v ((PA.numbers A.raw).mul_eval x j)
      rw [e]
      exact (PA.numbers C.raw).mul_eval _ _
    intro l
    exact C.raw.functional _ _ _ _ (l _ ((PA.numbers A.raw).mul_eval x j))
      ((PA.numbers C.raw).mul_eval _ _)
  refine A.nat_induct _ d ?_ i
  intro j ih
  rcases A.pred j with rfl|⟨n,rfl⟩
  · rw [C.zero_eq A,PA.Arithmetic.mul_zero,PA.Arithmetic.mul_zero,C.zero_eq A]
  rw [PA.Arithmetic.mul_step,C.succ_eq A,PA.Arithmetic.mul_step,C.add A h,ih n (A.lt_succ _)]

theorem pair (x y : N) :
    C.e (A.raw.pair x y) = C.raw.pair (C.e x) (C.e y) := by
  by_cases l : B.test lessIndex x y
  · rw [← (A.law x y).1 l,← (C.law _ _).1 ((C.lt _ _).mpr l),C.add A h,C.mul A h]
  rw [← (A.law x y).2 l,← (C.law _ _).2 (mt (C.lt _ _).mp l),C.add A h,C.add A h,C.mul A h]

theorem left (x : N) : C.e (A.raw.left x) = C.raw.left (C.e x) := by
  have e := C.pair A h (A.raw.left x) (A.raw.right x)
  rw [A.raw.pair_unpair] at e
  rw [e,C.raw.left_pair]

theorem right (x : N) : C.e (A.raw.right x) = C.raw.right (C.e x) := by
  have e := C.pair A h (A.raw.left x) (A.raw.right x)
  rw [A.raw.pair_unpair] at e
  rw [e,C.raw.right_pair]

#print axioms pair
end Other
end Compare
end OmegaY.PTO.Gap.Aux
