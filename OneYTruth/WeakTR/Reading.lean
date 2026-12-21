import OneYTruth.WeakTR.Source

/-! Internal well-ordering and the exact history quantifiers. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

variable {N R C : Type} (B : Structure N R C) (v : Val N R C)

def atStage (Z : C) (i : N) (X : R) :=
  B.rel 0 (fun _ => Z) ⟨fun _ => i, fun _ => X, fun _ => Z⟩

def before (L : R) (i j : N) :=
  ∃ k, B.test Raw.fstIndex k i ∧ B.test Raw.sndIndex k j ∧ B.mem k L

def InternalLinear (D L : R) :=
  ∀ i, B.mem i D → ¬before B L i i ∧
    ∀ j, B.mem j D → (B.eqN i j ∨ before B L i j ∨ before B L j i) ∧
      ∀ k, B.mem k D → before B L i j → before B L j k → before B L i k

def InternalWF (D L : R) :=
  ∀ S, (∃ i, B.mem i D ∧ B.mem i S) →
    ∃ i, B.mem i D ∧ B.mem i S ∧ ∀ j, B.mem j D → B.mem j S → ¬before B L j i

def InternalWO (D L : R) := InternalLinear B D L ∧ InternalWF B D L

def Earlier (D L : R) (E : C) (i : N) (H : C) :=
  ∀ j X, atStage B H j X ↔ B.mem j D ∧ before B L j i ∧ atStage B E j X

@[simp] theorem read_occ (Z i X) :
    B.holds v (occ Z i X) ↔ atStage B (v.ord Z) (v.num i) (v.real X) := Iff.rfl

@[simp] theorem read_bit (i X) :
    B.holds v (bit i X) ↔ B.mem (v.num i) (v.real X) := Iff.rfl

@[simp] theorem read_tst (t i j) :
    B.holds v (tst t i j) ↔ B.test t (v.num i) (v.num j) := Iff.rfl

@[simp] theorem read_equ (i j) :
    B.holds v (equ i j) ↔ B.eqN (v.num i) (v.num j) := Iff.rfl

theorem read_edge (L i j) (a : i ≠ 3) (b : j ≠ 3) :
    B.holds v (edge L i j) ↔ before B (v.real L) (v.num i) (v.num j) := by
  simp [edge,before,a,b]

theorem read_chain :
    B.holds v (chain 1 2) ↔ InternalLinear B (v.real 1) (v.real 2) := by
  simp [chain,Frame.holds,F.either_real,read_edge,InternalLinear]

theorem read_founded :
    B.holds v (founded 1 2) ↔ InternalWF B (v.real 1) (v.real 2) := by
  simp [founded,Frame.holds,read_edge,InternalWF]

theorem read_wo :
    B.holds v wellOrder ↔ InternalWO B (v.real 1) (v.real 2) := by
  rw [wellOrder,F.holds_both,read_chain,read_founded,InternalWO]

theorem read_history :
    B.holds v history ↔ Earlier B (v.real 1) (v.real 2) (v.ord 1) (v.num 0) (v.ord 0) := by
  simp [history,Frame.holds,read_edge,Earlier]

theorem no_self {D L : R} {E H : C} {i : N} (h : InternalWO B D L)
    (e : Earlier B D L E i H) (X : R) : ¬atStage B H i X := by
  intro a
  obtain ⟨d,l,_⟩ := (e i X).mp a
  exact (h.1 i d).1 l

theorem read_recursion (p : Form) :
    B.holds v (recursion p) ↔
      (InternalWO B (v.real 1) (v.real 2) → ∃ E, ∀ i, ∃ H,
        Earlier B (v.real 1) (v.real 2) E i H ∧
        ∀ X, atStage B E i X ↔ B.mem i (v.real 1) ∧
          B.holds ⟨update v.num 0 i, update v.real 0 X, update (update v.ord 1 E) 0 H⟩ p) := by
  simp [recursion,Frame.holds,read_wo,read_history]

theorem read_collect (i X Z : ℕ) (p : Form) :
    B.holds v (collect i X Z p) ↔ ∃ E, ∀ j Y, atStage B E j Y ↔
      B.holds ⟨update v.num i j, update v.real X Y, update v.ord Z E⟩ p := by
  simp [collect,Frame.holds]

#print axioms read_recursion

end OneY.WeakTR.Source
