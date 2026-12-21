import OneYTruth.WeakTR.EvaluatorPR

/-! Effective recognition of finite genuine histories, allowing every copy count including zero. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

def advance (s : Option (List ℕ)) (k : ℕ) :=
  s.bind fun v => if v = [] then none else some (compute v k)
def run (s : Option (List ℕ)) (p : List ℕ) := p.foldl advance s

theorem advance_pr : Primrec₂ advance := by
  apply Primrec₂.mk
  unfold advance
  apply Primrec.option_bind Primrec.fst
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const []))
    (Primrec.const none) (Primrec.option_some.comp
      (compute_pr.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))

theorem run_pr : Primrec₂ run :=
  Primrec₂.mk (Primrec.list_foldl (h:=fun _ z => advance z.1 z.2) Primrec.snd Primrec.fst
    (Primrec₂.mk (advance_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

theorem run_none (p : List ℕ) : run none p = none := by
  induction p with
  | nil => rfl
  | cons _ _ h => exact h

theorem run_ok (s : ZeroY.Expr) (p : List ℕ) :
    (run (some s.values) p).isSome = true ↔ History.tree.valid s p := by
  induction p generalizing s with
  | nil => exact iff_of_true rfl trivial
  | cons i p h =>
    change (run (advance (some s.values) i) p).isSome = true ↔
      s.values ≠ [] ∧ History.tree.valid (expand s i) p
    by_cases l : s.values = []
    · simp [advance,l,run_none]
    simp [advance,l,compute_eq,h]

theorem valid_pr {s : α → ZeroY.Expr} {p : α → List ℕ}
    (a : Primrec fun z => (s z).values) (b : Primrec p) :
    PrimrecPred fun z => History.tree.valid (s z) (p z) :=
  (Primrec.eq.comp (Primrec.option_isSome.comp
    (run_pr.comp (Primrec.option_some.comp a) b)) (Primrec.const true)).of_eq
    fun _ => run_ok _ _

theorem term_pr : Primrec fun m => (term m).val.values :=
  (compute_pr.comp (Primrec.const theta.values) Primrec.id).of_eq fun m => compute_eq _ m

theorem child_pr {s : α → ZeroY.Expr} {i : α → ℕ}
    (a : Primrec fun z => (s z).values) (b : Primrec i) :
    Primrec fun z => (expand (s z) (i z)).values :=
  (compute_pr.comp a b).of_eq fun _ => compute_eq _ _

#print axioms valid_pr
#print axioms term_pr

end OneY.WeakTR.Chart
