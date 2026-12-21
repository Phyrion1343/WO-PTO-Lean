import OneYTruth.WeakTR.Address

/-! A finite signature for the compiler. There are no quantifiers over declaration names. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Book
open Claim

abbrev Sheet := Context 0 1 1
abbrev Line := Claim 0 1 1
variable {p q : Form} {σ : Env} {s : Kind} {x y : ℕ}

def row (p : Form) : Form :=
  wellOrder.imp (history.both (.all .set 0 ((occ 1 0 0).iff ((bit 0 1).both p))))

noncomputable def seat (σ : Env) (p : Form) (i : ℕ) :=
  Env.put (Env.put (Env.put σ .num 0 i) .ord 1 (key σ p)) .ord 0 (name (.sectionAt σ p i))

noncomputable def seatPick (σ : Env) (s : Kind) (x : ℕ) (p : Form) :=
  Env.put σ s x (name (.pick σ s x p))

/-- The only free hypotheses of a ground refutation. In particular the
formula for a failed universal is asserted at its one designated name. -/
inductive Clause : Env → Form → Prop where
  | basic (σ : Env) {p} : Flat.Law p → Low p → Clause σ p
  | choose (σ : Env) (s : Kind) (x : ℕ) {p} : s ≠ .ord → Low p →
      Clause (seatPick σ s x p) (.imp p (.all s x p))
  | step (σ : Env) (i : ℕ) {p} : Body p → Clause (seat σ p i) (row p)

theorem low_all (h : s ≠ .ord) (x : ℕ) (l : Low p) : Low (.all s x p) := by
  cases s with
  | num => exact .num x l
  | set => exact .real x l
  | ord => contradiction

theorem low_wo : Low wellOrder := by
  unfold wellOrder chain founded F.either edge
  repeat first | apply Low.both | apply Low.imp | apply Low.neg | apply Low.exN |
    apply Low.real | apply Low.num | apply Low.bit | apply Low.tst | apply Low.equ | apply Low.bot

theorem low_row (l : Low p) : Low (row p) := by
  refine low_wo.imp (Low.both ?_ (.real 0 (Low.iff (.occ ..) (Low.both (.bit ..) l))))
  exact .num 1 (.real 0 (Low.iff (.occ ..) (Low.both (.bit ..)
    (Low.both ((Low.both (.tst ..) (Low.both (.tst ..) (.bit ..))).exN _) (.occ ..)))))

theorem Clause.low (a : Clause σ p) : Low p := by
  cases a with
  | basic _ _ l => exact l
  | choose _ _ x h l => exact l.imp (low_all h x l)
  | step _ _ h => exact low_row h.1

theorem pick_eq (σ s x p) :
    seatPick σ s x p s x = name (.pick σ s x p) := by
  simp [seatPick,Env.put]

theorem seat_eq (σ p i) :
    seat σ p i .ord 0 = name (.sectionAt σ p i) := by
  simp [seat,Env.put]

theorem older (σ : Env) : Older σ (ceiling σ+1) :=
  fun s i => Nat.lt_succ_of_le (below _ s i)

theorem Older.mono {n m} (l : Older σ n) (t : n ≤ m) : Older σ m :=
  fun s i => (l s i).trans_le t

theorem Older.put {n} (l : Older σ n) (s : Kind) (x : ℕ) (h : y < n) :
    Older (Env.put σ s x y) n := by
  intro t i
  rw [← Env.read_eq,Env.read_put,Val.val_write,Env.read_eq]
  split
  · exact h
  exact l _ _

#print axioms Clause.low

end Book

end OneY.WeakTR.Source
