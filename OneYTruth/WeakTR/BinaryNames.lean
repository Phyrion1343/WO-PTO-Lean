import OneYTruth.WeakTR.HistorySteps

/-! Finite tuples of number variables are encoded using the arithmetic pairing already available in the source. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


namespace Internal
open Transfer Fml
variable {N R O : Type} {B : Source.Structure N R O} [Nonempty N]
variable (h : ModelOf numberTruth B.test B.sets)

structure Program₂ (B : Source.Structure N R O) (f : ℕ → ℕ → ℕ) where
  value : Fn B (fun i => f i.unpair.1 i.unpair.2)

variable {f : ℕ → ℕ → ℕ}

noncomputable def build₂ (h : ModelOf numberTruth B.test B.sets) (v : Primrec₂ f) :
    Program₂ B f :=
  ⟨build h (v.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))⟩

def Program₂.eval (a : Program₂ B f) (A : Source.Numbers B) (x y : N) := a.value.app (A.raw.pair x y)

theorem Program₂.std (a : Program₂ B f) (x y z : ℕ) :
    standard a.value.index (Nat.pair x y) z ↔ f x y = z := by
  simp only [a.value.correct,Nat.unpair_pair]

def codePair (x y z : ℕ) : Fml :=
  (Fml.rel Raw.fstIndex z x).and (.rel Raw.sndIndex z y)

theorem pair_std (x y z : ℕ) (σ : ℕ → ℕ) :
    (codePair x y z).Real standard (fun _ => False) σ ↔ σ z = Nat.pair (σ x) (σ y) := by
  simp only [codePair,Fml.Real,Raw.standardModel.fst_graph,Raw.standardModel.snd_graph]
  constructor
  · rintro ⟨a,b⟩
    rw [a,b]
    exact (Nat.pair_unpair _).symm
  intro e
  rw [e]
  exact ⟨(Raw.standardModel.left_pair _ _).symm,(Raw.standardModel.right_pair _ _).symm⟩

omit [Nonempty N] in
theorem pair_eval (A : Source.Numbers B) (x y z : ℕ) (σ : ℕ → N) :
    (codePair x y z).Real B.test (fun _ => False) σ ↔ σ z = A.raw.pair (σ x) (σ y) := by
  simp only [codePair,Fml.Real,A.raw.fst_graph,A.raw.snd_graph]
  constructor
  · rintro ⟨a,b⟩
    rw [a,b,A.raw.pair_unpair]
  intro e
  rw [e,A.raw.left_pair,A.raw.right_pair]
  trivial

noncomputable def topNo (m : ℕ) := build₂ h (atTop_pr m)
noncomputable def heightNo (m : ℕ) := build₂ h (atHeight_pr m)
noncomputable def widthNo (m : ℕ) := build h (width_pr m)
noncomputable def countNo (m : ℕ) := build h (digit_pr m)
noncomputable def literal (k : ℕ) := build h (Primrec.const k : Primrec (fun _ : ℕ => k))

#print axioms Program₂.std
#print axioms pair_eval

end Internal
end Script

end OneY.WeakTR
