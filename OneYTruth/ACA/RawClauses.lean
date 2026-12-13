import OneYTruth.ACA.RawLanguage

/-! Semantic checks for the relational equations. A Core supplies only
the interpretations of the arithmetic symbols and uniqueness of outputs.
The equations for compound programs are read from the schema. -/
namespace OneY.PairPTO.ACA.Second.RawSyntax
open Nat.Partrec (Code)
open Calibration Raw Fml Transfer

variable {N : Type} {W : Nat → N → N → Prop} {P : N → Prop}
  (A : Core W) (ρ : Nat → N)

theorem real_pair (x y z) :
    (pair x y z).Real W P ρ ↔ A.G.pair (ρ x) (ρ y) = ρ z := (A.G.graph _ _ _).symm

theorem real_call (c : Code) (x y z : Nat) (hx : x < 10) (hy : y < 10) (hz : z < 10) :
    (call c x y z).Real W P ρ ↔ W (runIndex c) (A.G.pair (ρ x) (ρ y)) (ρ z) := by
  simp only [call,run,Real,real_pair A]
  simp [hx.ne,hy.ne,hz.ne]

theorem real_triple (c : Code) (x y z v : Nat)
    (hx : x < 9) (hy : y < 9) (hz : z < 9) (hv : v < 9) :
    (call₃ c x y z v).Real W P ρ ↔
      W (runIndex c) (A.G.pair (ρ x) (A.G.pair (ρ y) (ρ z))) (ρ v) := by
  simp only [call₃,Real,real_pair A,real_call A _ c x 9 v (by omega) (by decide) (by omega)]
  simp [hx.ne,hy.ne,hz.ne,hv.ne]

theorem real_order : order.Real W P ρ ↔
    (∀ x, ¬ W lessIndex x x) ∧
    (∀ x y z, W lessIndex x y → W lessIndex y z → W lessIndex x z) ∧
    (∀ x y, W lessIndex x y ∨ x = y ∨ W lessIndex y x) ∧
    (∀ x, ¬ W lessIndex x A.zero) ∧
    (∀ i j, ¬ W lessIndex j (A.S i) ↔ W lessIndex i j) ∧
    (∀ i, i = A.zero ∨ ∃ j, A.S j = i) := by
  have z : W (runIndex .zero) = _ := A.z
  have s : W (runIndex .succ) = _ := A.s
  simp only [order,run,lt,real_all,real_alt,real_arr,real_iff,Real,z,s]
  simp [eq_comm (a := A.zero)]

theorem real_coding : coding.Real W P ρ ↔
    (∀ a b, ¬ W lessIndex (A.G.pair a b) a ∧ ¬ W lessIndex (A.G.pair a b) b) ∧
    (∀ c n x, ∃ d, A.lookup (A.G.pair d n) = x ∧
      ∀ i, W lessIndex i n → A.lookup (A.G.pair d i) = A.lookup (A.G.pair c i)) := by
  have u : W (runIndex lookupCode) = _ := A.u
  simp (disch := decide) only [coding,lt,real_all,real_arr,Real,real_pair A,real_call A,u]
  simp
  intro _
  exact forall_congr' fun c => forall_congr' fun n => forall_congr' fun x =>
    exists_congr fun d => and_congr Iff.rfl (forall_congr' fun i =>
      imp_congr Iff.rfl eq_comm)

theorem real_test (c : Code) : (test c).Real W P ρ ↔
    ∀ x y, W (indexOf c) x y ↔ W (runIndex c) (A.G.pair x y) (A.S A.zero) := by
  have z : W (runIndex .zero) = _ := A.z
  have s : W (runIndex .succ) = _ := A.s
  simp (disch := decide) only [test,run,real_all,real_iff,Real,real_call A,z,s]
  simp

theorem real_eval (c d : Code) : (eval c d).Real W P ρ ↔
    (∀ x y, W (runIndex (.pair c d)) x y ↔
      ∃ u v, W (runIndex c) x u ∧ W (runIndex d) x v ∧ A.G.pair u v = y) ∧
    (∀ x y, W (runIndex (.comp c d)) x y ↔ ∃ u, W (runIndex d) x u ∧ W (runIndex c) u y) := by
  simp only [eval,run,real_all,real_iff,Real,real_pair A]
  simp

theorem real_recurse (c d : Code) : (recurse c d).Real W P ρ ↔
    (∀ a y, W (runIndex (.prec c d)) (A.G.pair a A.zero) y ↔ W (runIndex c) a y) ∧
    (∀ a i y, W (runIndex (.prec c d)) (A.G.pair a (A.S i)) y ↔
      ∃ u, W (runIndex (.prec c d)) (A.G.pair a i) u ∧
        W (runIndex d) (A.G.pair a (A.G.pair i u)) y) := by
  have z : W (runIndex .zero) = _ := A.z
  have s : W (runIndex .succ) = _ := A.s
  simp (disch := decide) only [recurse,run,real_all,real_iff,Real,real_call A,real_triple A,z,s]
  simp

theorem real_search (c : Code) : (search c).Real W P ρ ↔
    ∀ a m y, W (runIndex (.rfind' c)) (A.G.pair a m) y ↔
      ¬ W lessIndex y m ∧ W (runIndex c) (A.G.pair a y) A.zero ∧
        ∀ t, ¬ W lessIndex t m → W lessIndex t y →
          ∃ v, W (runIndex c) (A.G.pair a t) v ∧ v ≠ A.zero := by
  have z : W (runIndex .zero) = _ := A.z
  simp (disch := decide) only [search,run,lt,real_all,real_iff,real_arr,Real,real_call A,z]
  simp


end OneY.PairPTO.ACA.Second.RawSyntax
