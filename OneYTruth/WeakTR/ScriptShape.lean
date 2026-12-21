import OneYTruth.WeakTR.ScriptInduction
import OneYTruth.WeakTR.AllSteps

/-! Reachability of each numerical state, with all edge invariants proved for every encoded history. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


open Seed

theorem reachable_run {s : ZeroY.Expr} {v : List ℕ} {l : List ℕ}
    (h : Chart.run (some s.values) l = some v) :
    ∃ t : ZeroY.Expr, ExpansionPath s t ∧ t.values = v := by
  induction l generalizing s with
  | nil => exact ⟨s,.refl s,Option.some.inj h⟩
  | cons k l ih =>
    change Chart.run (Chart.advance (some s.values) k) l = some v at h
    by_cases t : s.values = []
    · simp [Chart.advance,t,Chart.run_none] at h
    simp only [Chart.advance,Option.bind_some,t,if_false,Chart.compute_eq] at h
    obtain ⟨u,a,b⟩ := ih h
    exact ⟨u,(ExpansionPath.single s k).trans a,b⟩

theorem reachable (m i : ℕ) :
    ∃ t : ZeroY.Expr, ExpansionPath (F m) t ∧ t.values = state m i :=
  reachable_run (s:=F m) (done m i)

noncomputable def expr (m i : ℕ) := (reachable m i).choose
theorem genuine (m i : ℕ) : ExpansionPath (F m) (expr m i) :=
  (reachable m i).choose_spec.1
theorem reads (m i : ℕ) : (expr m i).values = state m i := (reachable m i).choose_spec.2

theorem shape (m i : ℕ) : Ground (expr m i) := all_shapes m (genuine m i)

theorem expr_step (h : Child m p q) :
    (expr m p).values ≠ [] ∧ expr m q = expand (expr m p) (digit m q) := by
  have r := done m q
  rw [dig h,Chart.run,List.foldl_append] at r
  change Chart.advance (Chart.run _ _) _ = _ at r
  rw [done,← reads,← reads] at r
  by_cases l : (expr m p).values = []
  · simp [Chart.advance,l] at r
  simp only [Chart.advance,Option.bind_some,l,if_false,Chart.compute_eq,Option.some.injEq] at r
  exact ⟨l,ZeroY.Expr.ext r.symm⟩

theorem expr_pr (m : ℕ) : Primrec fun i => (expr m i).values :=
  by
    simp_rw [reads]
    unfold state
    exact (Primrec.option_getD.comp (Chart.run_pr.comp (Primrec.const _) (path_pr m)) (Primrec.const []))

#print axioms shape
#print axioms expr_step
end Script

end OneY.WeakTR
