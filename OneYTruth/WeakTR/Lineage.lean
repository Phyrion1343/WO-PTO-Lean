import OneYTruth.WeakTR.BudgetCollision

/-! A bottom subtree with equal height and parent data can be represented by its list of local parent profiles. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

def localRef (x : ℕ) : Option ℕ → Option ℕ
  | none => none
  | some z => if z < x then none else some (z-x)

noncomputable def signatureAt (s : ZeroY.Expr) (x y : ℕ) :=
  (ht s y,top s y,fun r => localRef x (par s r y))

noncomputable def shapeList (s : ZeroY.Expr) (x n : ℕ) :=
  (List.range (n-x)).map fun i => signatureAt s x (x+i)

theorem CropMap.sign (d : CropMap s u a n x m f) (ax : a ≤ x) (v : a ≤ y) (l : y+1 < n) :
    signatureAt u x (f y) = signatureAt s a y := by
  obtain ⟨_,_,_,q,p⟩ := d
  obtain ⟨_,r,t,e⟩ := q _ v l
  unfold signatureAt
  rw [r,t]
  refine congrArg (fun g => (ht s y,top s y,g)) ?_
  funext i
  rw [e]
  cases g : par s i y with
  | none => rfl
  | some z =>
    have b := (bounded_parent g).1
    simp only [Option.map_some,localRef]
    by_cases k : z < a
    · rw [p _ k,if_pos k]
      rw [if_pos (k.trans_le ax)]
    rw [(q _ (le_of_not_gt k) (by omega)).1,if_neg k,if_neg (by omega),Nat.add_sub_cancel_left]

#print axioms CropMap.sign

end Seed

end OneY.WeakTR
