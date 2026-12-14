import OneYTruth.Gap.Clock
import OneYTruth.Gap.FairBridge

/-!
# Finite families of blocks
A fixed finite number of blocks can be handled by successive definitions.
The first coordinate becomes a relation name. The recursion inside one block
still uses the original number of coordinates. This module concerns equations,
address order, and layer budgets. No translation of object syntax is assumed.
-/
namespace OmegaY.PTO.Gap.Blocks
open Ordinal
open scoped Ordinal
variable {k m : ℕ}

noncomputable def total (v : Fin k → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => 0
  | j+1 => total v j + (if h : j < k then v ⟨j,h⟩ else 0)

noncomputable def encode (v : Fin k → Ordinal.{0}) (i : Fin k) :=
  total v (i.val+1)

theorem legal (v : Fin k → Ordinal.{0}) : Monotone (encode v) := by
  have m : Monotone (total v) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [total]
    exact le_self_add
  exact fun i j hij => m (Nat.succ_le_succ hij)

theorem digit (v : Fin k → Ordinal.{0}) (i : Fin k) :
    encode v i = total v i.val + v i := by
  simp only [encode, total, dif_pos i.isLt]

theorem below_head {a : Ordinal.{0}} (h : OneYTruth.Gap.Clock.Head a)
    (v : Fin k → Ordinal.{0}) (small : ∀ i, v i < a) (i : Fin k) : encode v i < a := by
  have add := isPrincipal_add_of_isPrincipal_mul h.closed (ne_of_gt h.two_lt)
  have zero := omega0_pos.trans h.large
  have bd (j : ℕ) : total v j < a := by
    induction j with
    | zero => exact zero
    | succ j ih =>
      rw [total]
      apply add ih
      split
      · exact small _
      · exact zero
  exact bd _

theorem increasing {v w : Fin k → Ordinal.{0}} (h : toLex v < toLex w) :
    toLex (encode v) < toLex (encode w) := by
  obtain ⟨i,pre,lt⟩ := h
  have eq (j : ℕ) (hj : j ≤ i.val) : total v j = total w j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ok : j < k := (Nat.lt_of_succ_le hj).trans i.isLt
      simp only [total, dif_pos ok, ih (Nat.le_of_succ_le hj)]
      rw [show v ⟨j,ok⟩ = w ⟨j,ok⟩ from pre _ (Nat.lt_of_succ_le hj)]
  refine ⟨i, fun j hj => eq _ (Nat.succ_le_of_lt hj), ?_⟩
  change encode v i < encode w i
  rw [digit, digit, eq _ le_rfl]
  exact (add_lt_add_iff_left _).mpr lt

/-! No assumption of external well-foundedness or positivity. -/
variable {I Z : Type} [LinearOrder I]
abbrev Family (m : ℕ) (I Z : Type) := Fin m → I → Z → Prop
abbrev Body (m : ℕ) (I Z : Type) := Fin m → I → Z → Family m I Z → Prop

def past (H : Family m I Z) (j : Fin m) (x : I) : Family m I Z :=
  fun l y z => (l < j ∨ l = j ∧ y < x) ∧ H l y z

/-- Completed relations on earlier blocks, strict local history on this one. -/
def splice (H : Family m I Z) (j : Fin m) (row : I → Z → Prop) (x : I) :
    Family m I Z :=
  fun l y z => (l < j ∧ H l y z) ∨ (l = j ∧ y < x ∧ row y z)

def Prefix (F : Body m I Z) (n : ℕ) (H : Family m I Z) : Prop :=
  ∀ j : Fin m, j.val < n → ∀ x z, H j x z ↔ F j x z (past H j x)

def Local (F : Body m I Z) (H : Family m I Z) (j : Fin m) (row : I → Z → Prop) : Prop :=
  ∀ x z, row x z ↔ F j x z (splice H j row x)

theorem install {F : Body m I Z} {H : Family m I Z} {j : Fin m} {row : I → Z → Prop}
    (old : Prefix F j.val H) (step : Local F H j row) :
    Prefix F (j.val + 1) (Function.update H j row) := by
  intro l hl x z
  rcases lt_or_eq_of_le (show l ≤ j from Nat.le_of_lt_succ hl) with lt | rfl
  · have agree : past (Function.update H j row) l x = past H l x := by
      funext i y t
      by_cases h : i = j
      · subst i
        simp [past, lt.ne', not_lt_of_ge lt.le]
      · simp [past, Function.update_of_ne h]
    rw [agree, Function.update_of_ne lt.ne]
    exact old l lt x z
  · have agree : past (Function.update H l row) l x = splice H l row x := by
      funext i y t
      by_cases h : i = l
      · subst i
        simp [past,splice]
      · simp [past,splice,h]
    rw [agree,Function.update_self]
    exact step x z

theorem unroll (F : Body m I Z)
    (solve : ∀ (j : Fin m) (H : Family m I Z), Prefix F j.val H →
      ∃ row, Local F H j row) :
    ∃ H, ∀ j x z, H j x z ↔ F j x z (past H j x) := by
  have build (n : ℕ) (hn : n ≤ m) : ∃ H, Prefix F n H := by
    induction n with
    | zero => exact ⟨fun _ _ _ => False,fun j l => (Nat.not_lt_zero j.val l).elim⟩
    | succ n ih =>
      obtain ⟨H,h⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨row,r⟩ := solve ⟨n,hn⟩ H h
      exact ⟨_,install h r⟩
  obtain ⟨H,p⟩ := build m le_rfl
  exact ⟨H,fun j => p j j.isLt⟩

/-- Charge each history to a larger finite bound. The finite cut itself
is not assumed to be closed under addition. -/
theorem finite_cost {a ν η : Ordinal.{0}} (h : OneYTruth.Gap.Clock.Head a)
    (hk : 0 < k) (p q : ℕ)
    (n : ν ≤ a ^ k * (p : Ordinal)) (e : η ≤ a ^ k * (q : Ordinal)) :
    ν + ω ^ (2 : ℕ) * (η + 2) < a ^ k * ((p + q + 1 : ℕ) : Ordinal) := by
  have s : η + 2 < a ^ k * ((q + 1 : ℕ) : Ordinal) := by
    rw [Nat.cast_succ, mul_add_one]
    exact add_lt_add_of_le_of_lt e (h.two_lt.trans_le (h.le_pow hk))
  have t : 0 < ω ^ (2 : ℕ) := by rw [pow_two]; exact mul_pos omega0_pos omega0_pos
  have u := mul_lt_mul_of_pos_left s t
  rw [← mul_assoc, h.absorb t h.sq_lt hk] at u
  rw [Nat.add_assoc, Nat.cast_add, mul_add (a ^ k)]
  exact add_lt_add_of_le_of_lt n u

#print axioms increasing
#print axioms unroll
#print axioms finite_cost
end OmegaY.PTO.Gap.Blocks
