import OneYTruth.WeakTR.FlatProof

/-! Numbering all closed requests with every parameter older than its response. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Book
open Claim

/-- Only picks and independent recursions allocate new names.
A section is a restriction of the output of one named declaration. -/
inductive Request where
  | pick (σ : Env) (s : Kind) (x : ℕ) (p : Form)
  | seal (σ : Env) (p : Form)
  | sectionAt (σ : Env) (p : Form) (i : ℕ)
  deriving Countable

def Body (p : Form) := Low p ∧ ∀ i, p.free .ord i → i = 0

def Request.legal : Request → Prop
  | .pick _ s _ p => s ≠ .ord ∧ Low p
  | .seal _ p | .sectionAt _ p _ => Body p

def Older (σ : Env) (n : ℕ) := ∀ s j, σ s j < n

noncomputable local instance : Fintype Kind := Fintype.ofFinite Kind

noncomputable def ceiling (σ : Env) :=
  Finset.univ.sup (fun s => (σ s).support.sup (σ s))

theorem below (σ : Env) (s : Kind) (i : ℕ) : σ s i ≤ ceiling σ := by
  by_cases h : σ s i = 0
  · simp [h]
  exact (Finset.le_sup (f:=σ s) (Finsupp.mem_support_iff.mpr h)).trans
    (Finset.le_sup (f:=fun t => (σ t).support.sup (σ t)) (Finset.mem_univ s))

noncomputable def code := (exists_injective_nat Request).choose
theorem unique : Injective code := (exists_injective_nat Request).choose_spec

noncomputable def index (r : Request) (k : ℕ) := Nat.pair k (code r) + 1
noncomputable def key (σ : Env) (p : Form) := index (.seal σ p) (ceiling σ)

noncomputable def floorName : Request → ℕ
  | .pick σ _ _ _ | .seal σ _ => ceiling σ
  | .sectionAt σ p i => max (key σ p) i

noncomputable def name (r : Request) := index r (floorName r)

theorem distinct : Injective name := by
  intro r t h
  exact unique (Nat.pair_eq_pair.mp (Nat.succ.inj h)).2

theorem after (r : Request) : floorName r < name r :=
  Nat.lt_succ_of_le (Nat.left_le_pair _ _)

theorem pick_old (σ s x p) : Older σ (name (.pick σ s x p)) :=
  fun t i => (below σ t i).trans_lt (after (.pick σ s x p))

theorem key_old (σ p) : Older σ (key σ p) :=
  fun t i => (below σ t i).trans_lt (after (.seal σ p))

theorem prior (σ p i) :
    key σ p < name (.sectionAt σ p i) ∧ i < name (.sectionAt σ p i) :=
  max_lt_iff.mp (after (.sectionAt σ p i))

theorem finite_book (n : ℕ) : {r | name r < n ∧ r.legal}.Finite :=
  ((Set.finite_Iio n).preimage distinct.injOn).subset fun _ a => a.1

#print axioms prior
#print axioms finite_book

end Book

end OneY.WeakTR.Source
