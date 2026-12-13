import OneYTruth.OmegaPTO.FairStage
import OneYTruth.ACA

/-! A finite enumeration bound for all keys on a stage. The bound uses
the same pairing function as the scheduler. Efficiency is immaterial. -/
namespace OmegaY.PTO.Fair.Code
open Keys OneY.PairPTO Source.Schedule Sparse.Least

variable {K n x : Nat} {t : Key K Nat}

def cap (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => code n (cap n k)

theorem mono_code {x y u v : Nat} (a : x ≤ u) (b : y ≤ v) : code x y ≤ code u v := by
  have h : Monotone Source.Schedule.start := monotone_nat_of_le_succ (by intro i; rw [Source.Schedule.start]; omega)
  exact Nat.add_le_add (h (Nat.add_le_add a b)) a

theorem bounded (f : Nat → Nat) (h : ∀ i, i < K → f i ≤ n) : pack f K ≤ cap n K := by
  induction K generalizing f with
  | zero => exact le_rfl
  | succ K ih =>
    exact mono_code (h _ (Nat.zero_lt_succ _)) (ih _ (fun i l => h _ (Nat.succ_lt_succ l)))

theorem number_le (h : Fits t x) (l : x < n) : number t ≤ cap n K := by
  apply bounded
  intro j hj
  rw [dif_pos hj]
  cases e : t ⟨j,hj⟩ with
  | top => exact Nat.zero_le _
  | coe z => exact Nat.succ_le_of_lt ((h.2 _ z e).trans_lt l)

def indices (K n : Nat) := List.range (cap n K + 1)

theorem covers (h : Fits t x) (l : x < n) : number t ∈ indices K n :=
  List.mem_range.mpr (Nat.lt_succ_of_le (number_le h l))

theorem pr_indices (K : Nat) : Primrec (indices K) := by
  have p (k : Nat) : Primrec fun n => cap n k := by
    induction k with
    | zero => exact Primrec.const 0
    | succ k h => exact Source.Code.primrec_code.comp Primrec.id h
  exact Primrec.list_range.comp (Primrec.succ.comp (p K))

end OmegaY.PTO.Fair.Code
