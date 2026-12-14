import OneYTruth.Gap.GOneCalcBase

/-! A single quantified pair axiom, including nonstandard layer bounds. -/
namespace OmegaY.PTO.Gap.GOneCalc
open OneY.PairPTO.ACA Second Formula Raw PairClause Transfer Function
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {ρ : ℕ → N} {η : ℕ → N → Prop}

def clauses : Fml :=
  (all' 0 (all' 1 (all' 2 (arr (.rel 0 0 1) (arr (.rel 0 1 2) (.rel 0 0 2)))))).and
    (seed.and (weaken.and reflect))

theorem read_clauses {V : ℕ → N → N → Prop} (B : PairClause.Reading V) (σ : ℕ → N) :
    clauses.Real V (fun _ => False) σ ↔ Laws B := by
  simp (disch := decide) only [clauses,seed,weaken,Transfer.real_all,real_arr,Fml.Real,
    B.real_edge,B.real_reflect]
  simp
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.trans,h.seed,h.weaken,h.reflect⟩⟩

def safe : Fml → Bool
  | .eq _ _ => true
  | .rel i x y => decide (x < 30 ∧ y < 30 ∧ i < 7)
  | .pred _ => false
  | .neg p => safe p
  | .and p q => safe p && safe q
  | .ex x p => decide (x ≠ 31) && safe p

set_option maxRecDepth 4096 in
theorem scoped_clauses : safe clauses = true := by decide +kernel

def sym : ℕ → ℕ
  | 2 => lessIndex
  | 3 => fstIndex
  | 4 => sndIndex
  | 5 => lookupIndex
  | _ => 0

def translate : Fml → Formula
  | .eq x y => .eq x y
  | .rel i x y => if i < 2 then Sentence.coded i x y else if i = 6 then
      .neg (.rel lessIndex 31 x) else if i < 6 then .rel (sym i) x y else .neg (.eq x x)
  | .pred x => .eq x x
  | .neg p => .neg (translate p)
  | .and p q => .and (translate p) (translate q)
  | .ex x p => .ex x (translate p)

theorem translated (p : Fml) (ok : safe p = true) :
    (translate p).Real W D ρ η ↔ p.Real (language W (ρ 31) (η 0) (η 1)) (fun _ => False) ρ := by
  induction p generalizing ρ with
  | eq => rfl
  | rel i x y =>
    simp [safe] at ok
    rw [translate]
    by_cases a : i < 2
    · rw [if_pos a,Sentence.real_coded ok.1 ok.2.1]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
    rw [if_neg a]
    rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega)
      with rfl|rfl|rfl|rfl|rfl <;> rfl
  | pred => contradiction
  | neg _ ih => exact not_congr (ih ok)
  | and p q ih jh =>
    rw [safe,Bool.and_eq_true] at ok
    exact and_congr (ih ok.1) (jh ok.2)
  | ex i p ih =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine exists_congr fun x => ?_
    rw [ih ok.2,update_of_ne ok.1.symm]

def statement : Formula :=
  .all 31 (.exSet 0 (.exSet 1 (.and (translate clauses) Sentence.wellFounded)))

theorem real_statement (A : Raw W) :
    statement.Real W D ρ η ↔ ∀ r, Witness A D r := by
  simp only [statement,Formula.real_all,Real,translated _ scoped_clauses,Sentence.real_wellFounded]
  simp only [update_self,update_of_ne (show (0:ℕ) ≠ 1 by decide)]
  exact forall_congr' fun r => exists_congr fun L => and_congr Iff.rfl
    (exists_congr fun E => and_congr Iff.rfl
      (and_congr (read_clauses (reading A r L E) _) Iff.rfl))

#print axioms real_statement
end OmegaY.PTO.Gap.GOneCalc
