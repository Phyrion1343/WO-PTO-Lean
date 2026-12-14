import Mathlib.SetTheory.Ordinal.Principal

/-!
# Ordinal bounds for the thin Gap clocks

This file proves the external ordinal arithmetic in the placement argument.
An open cut has height `a ^ k * ω`. A finite prefix uses the grid of
`(a + 1) ^ k * (N + 1)` addresses, with an ω-long clock step per address.
The hypotheses on the head are stated explicitly. The lemmas here do not
assert the existence of a satisfaction table in any particular model.
-/

namespace OneYTruth.Gap.Clock

open Ordinal
open scoped Ordinal

universe u

variable {a : Ordinal.{u}} {k : ℕ}

/-- The closure assumptions on the old ordinal indices. -/
structure Head (a : Ordinal.{u}) : Prop where
  large : ω < a
  closed : IsPrincipal (· * ·) a

namespace Head

variable (h : Head a)
include h

theorem two_lt : 2 < a := by
  have fin : (2 : Ordinal.{u}) < ω := by simpa using natCast_lt_omega0.{u} 2
  exact fin.trans h.large

theorem sq_lt : ω ^ (2 : ℕ) < a := by
  rw [pow_two]
  exact h.closed h.large h.large

theorem pow_positive (n : ℕ) : 0 < a ^ n := by
  rw [← opow_natCast]
  exact opow_pos _ (omega0_pos.trans h.large)

theorem le_pow (hk : 0 < k) : a ≤ a ^ k := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ j =>
    rw [pow_succ]
    exact Ordinal.le_mul_right a (h.pow_positive j)

theorem absorb {x : Ordinal.{u}} (hx : 0 < x) (l : x < a) (hk : 0 < k) :
    x * a ^ k = a ^ k := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ j =>
    rw [pow_succ', ← mul_assoc, isPrincipal_mul_iff_mul_left_eq.mp h.closed x hx l]

theorem grid_base_lt (n : ℕ) : (a + 1) ^ n < a ^ n * 2 := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact one_lt_two
  | succ n ih =>
    have e : (a + 1) ^ n * a ≤ a ^ n * a := by
      calc
        _ ≤ a ^ n * 2 * a := mul_le_mul_left ih.le _
        _ = _ := by
          rw [mul_assoc, isPrincipal_mul_iff_mul_left_eq.mp h.closed 2
            (zero_lt_one.trans one_lt_two) h.two_lt]
    have l : (a + 1) ^ n < a ^ n * a :=
      ih.trans (mul_lt_mul_of_pos_left h.two_lt (h.pow_positive n))
    rw [pow_succ, pow_succ, mul_add_one, Ordinal.mul_two]
    exact add_lt_add_of_le_of_lt e l

theorem grid_bound (N : ℕ) :
    (a + 1) ^ k * ((N + 1 : ℕ) : Ordinal) ≤ a ^ k * ((2 * (N + 1) : ℕ) : Ordinal) := by
  rw [natCast_mul, Nat.cast_ofNat, ← mul_assoc]
  exact mul_le_mul_left (h.grid_base_lt k).le _

theorem clock_bound (hk : 0 < k) (N : ℕ) {i : Ordinal.{u}}
    (hi : i < (a + 1) ^ k * ((N + 1 : ℕ) : Ordinal)) :
    a + ω + ω * i + ω ≤ a ^ k * ((2 * N + 4 : ℕ) : Ordinal) := by
  have ha := h.le_pow hk
  have hw : ω ≤ a ^ k := h.large.le.trans ha
  have startBound : a + ω ≤ a ^ k * 2 := by
    rw [Ordinal.mul_two]
    exact add_le_add ha hw
  have step : ω * (i + 1) ≤ a ^ k * ((2 * (N + 1) : ℕ) : Ordinal) := by
    have succBound : i + 1 ≤ (a + 1) ^ k * ((N + 1 : ℕ) : Ordinal) := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_iff.mpr hi
    calc
      _ ≤ ω * (a ^ k * ((2 * (N + 1) : ℕ) : Ordinal)) :=
        mul_le_mul_right (succBound.trans (h.grid_bound N)) _
      _ = _ := by rw [← mul_assoc, h.absorb omega0_pos h.large hk]
  rw [add_assoc, ← mul_add_one, show 2 * N + 4 = 2 + 2 * (N + 1) by omega,
    Nat.cast_add, Nat.cast_ofNat, mul_add (a ^ k)]
  exact add_le_add startBound step

theorem clock_lt (hk : 0 < k) (N : ℕ) {i : Ordinal.{u}}
    (hi : i < (a + 1) ^ k * ((N + 1 : ℕ) : Ordinal)) :
    a + ω + ω * i + ω < a ^ k * ((4 * N + 40 : ℕ) : Ordinal) := by
  apply lt_of_le_of_lt (h.clock_bound hk N hi)
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) (h.pow_positive k)

theorem history_step (hk : 0 < k) (m : ℕ) :
    ω ^ (2 : ℕ) * (a ^ k * (m : Ordinal) + 1) <
      a ^ k * ((m + 1 : ℕ) : Ordinal) := by
  have E := h.absorb (x := ω ^ (2 : ℕ)) (by
    rw [pow_two]
    exact mul_pos omega0_pos omega0_pos) h.sq_lt hk
  rw [mul_add_one, ← mul_assoc, E, Nat.cast_succ, mul_add_one]
  exact (add_lt_add_iff_left _).mpr (h.sq_lt.trans_le (h.le_pow hk))

theorem height_lt (m : ℕ) :
    a ^ k * (m : Ordinal) < a ^ k * ω :=
  mul_lt_mul_of_pos_left (natCast_lt_omega0 m) (h.pow_positive k)

theorem history_lt (hk : 0 < k) (N : ℕ) :
    ω ^ (2 : ℕ) * (a ^ k * ((4 * N + 40 : ℕ) : Ordinal) + 1) < a ^ k * ω :=
  (h.history_step hk (4 * N + 40)).trans (h.height_lt _)

/-- Starting with any old parameters, a fresh history of length below the
open cut, with two spare blocks of microsteps, still fits below that cut. -/
theorem prefix_lt (hk : 0 < k) {ν η : Ordinal.{u}}
    (hν : ν < a ^ k * ω) (hη : η < a ^ k * ω) :
    ν + ω ^ (2 : ℕ) * (η + 2) < a ^ k * ω := by
  have add := isPrincipal_add_mul_of_isPrincipal_add (a ^ k) one_lt_omega0.ne'
    isPrincipal_add_omega0
  have l : 2 < a ^ k * ω :=
    (h.two_lt.trans_le (h.le_pow hk)).trans_le (Ordinal.le_mul_left _ omega0_pos)
  have pos : 0 < ω ^ (2 : ℕ) := by
    rw [pow_two]
    exact mul_pos omega0_pos omega0_pos
  apply add hν
  calc
    _ < ω ^ (2 : ℕ) * (a ^ k * ω) := mul_lt_mul_of_pos_left (add hη l) pos
    _ = _ := by rw [← mul_assoc, h.absorb pos h.sq_lt hk]

end Head

end OneYTruth.Gap.Clock

#print axioms OneYTruth.Gap.Clock.Head.grid_base_lt
#print axioms OneYTruth.Gap.Clock.Head.clock_lt
#print axioms OneYTruth.Gap.Clock.Head.history_lt
#print axioms OneYTruth.Gap.Clock.Head.prefix_lt
