import OneYTruth.Gap.Theory
import OneYTruth.Gap.Parse
import OneYTruth.Gap.Pure
import OneYTruth.Gap.Val

/-!
# A concrete syntax and satisfaction table for the thin theory

All formula codes carry their arity. A binder appends a variable. The
parameter test accepts a formula on one additional variable, so the
subset named by Def uses the last position. This also defines subsets
of the empty domain using the empty tuple. Existence of a parsing set
is an internal syntax test, without an external induction on its size.
-/
namespace OmegaY.PTO.Gap.Thin.Truth
open OneY.PairPTO.ACA.Second Reduct Formula Function
open Levels
open Parse (well node)
open _root_.OmegaY.PTO.Gap.Thin.Pure (length)
open Val (append)
variable {U : Type} {V : ℕ → U → U → Prop} {σ : ℕ → U}
  {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

/-- Fixed slots are a=4, valuations=5, table=6, formula=7,
valuation=8, arity=9, payload=10. -/
def atom (member : Bool) : Formula :=
  .ex 11 (.ex 12 (.ex 13 (.ex 14 (.and (Graph.pair 10 11 12)
    (.and (Graph.entry 8 11 13) (.and (Graph.entry 8 12 14)
      (if member then bel 13 14 else .eq 13 14)))))))

def conj : Formula :=
  .ex 11 (.ex 12 (.and (Graph.pair 10 11 12)
    (.and (Graph.entry 6 11 8) (Graph.entry 6 12 8))))

def someValue : Formula :=
  .ex 11 (.ex 12 (.and (bel 11 4) (.and (bel 12 5)
    (.and (append 8 11 12) (Graph.entry 6 10 12)))))

def clause : Formula :=
  .ex 10 (alt (.and (node 7 9 0 10) (atom false))
    (alt (.and (node 7 9 1 10) (atom true))
    (alt (.and (node 7 9 2 10) (.neg (Graph.entry 6 10 8)))
    (alt (.and (node 7 9 3 10) conj) (.and (node 7 9 4 10) someValue)))))

def admissible : Formula := .and (bel 8 5) (.and (length 8 9) (well 7 9))

/-- Reject junk graph elements, wrong arities and invalid assignments. -/
def clean : Formula :=
  .all 10 (.imp (bel 10 6) (.ex 7 (.ex 8 (.ex 9
    (.and (Graph.pair 10 7 8) admissible)))))

def equations : Formula :=
  .all 7 (.all 8 (.all 9 (.imp admissible (iffF (Graph.entry 6 7 8) clause))))

def row : Formula := .and (Val.domain 4 5) (.and clean equations)
def params : Formula :=
  .ex 16 (.ex 17 (.and (length 13 16) (.and (Check.succOf 16 17) (well 12 17))))
def change : Formula := append 13 14 15

theorem atom_matrix (b : Bool) : Matrix false (atom b) := by
  have h : Matrix false (if b then bel 13 14 else .eq 13 14) := by
    cases b
    · exact .eq _ _
    · exact .mem _ _
  exact Val.ex_matrix _ (Val.ex_matrix _ (Val.ex_matrix _ (Val.ex_matrix _
    (.both (Pure.pair_matrix _ _ _) (.both (Pure.entry_matrix _ _ _)
      (.both (Pure.entry_matrix _ _ _) h))))))

theorem conj_matrix : Matrix false conj :=
  Val.ex_matrix _ (Val.ex_matrix _ (.both (Pure.pair_matrix _ _ _)
    (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _))))
theorem some_matrix : Matrix false someValue :=
  Val.ex_matrix _ (Val.ex_matrix _ (.both (.mem _ _) (.both (.mem _ _)
    (.both (Val.append_matrix _ _ _) (Pure.entry_matrix _ _ _)))))
theorem clause_matrix : Matrix false clause :=
  Val.ex_matrix _ (Val.alt_matrix (.both (Parse.node_matrix _ _ _ _) (atom_matrix _))
    (Val.alt_matrix (.both (Parse.node_matrix _ _ _ _) (atom_matrix _))
      (Val.alt_matrix (.both (Parse.node_matrix _ _ _ _) (.neg (Pure.entry_matrix _ _ _)))
        (Val.alt_matrix (.both (Parse.node_matrix _ _ _ _) conj_matrix)
          (.both (Parse.node_matrix _ _ _ _) some_matrix)))))
theorem admissible_matrix : Matrix false admissible :=
  .both (.mem _ _) (.both (Pure.length_matrix _ _) (Parse.well_matrix _ _))
theorem clean_matrix : Matrix false clean :=
  Val.all_matrix _ (Val.imp_matrix (.mem _ _) (Val.ex_matrix _
    (Val.ex_matrix _ (Val.ex_matrix _ (.both (Pure.pair_matrix _ _ _) admissible_matrix)))))
theorem equations_matrix : Matrix false equations :=
  Val.all_matrix _ (Val.all_matrix _ (Val.all_matrix _ (Val.imp_matrix admissible_matrix
    (Val.iff_matrix (Pure.entry_matrix _ _ _) clause_matrix))))
theorem row_matrix : Matrix false row :=
  .both (Val.domain_matrix _ _) (.both clean_matrix equations_matrix)
theorem params_matrix : Matrix false params :=
  Val.ex_matrix _ (Val.ex_matrix _ (.both (Pure.length_matrix _ _)
    (.both (Pure.succ_matrix _ _) (Parse.well_matrix _ _))))

theorem atom_slots (b : Bool) (i) (h : (atom b).free false i) : i = 8 ∨ i = 10 := by
  have p := @Pure.pair_slots 10 11 12 i
  have e := @Pure.entry_slots 8 11 13 i
  have d := @Pure.entry_slots 8 12 14 i
  cases b <;> simp only [atom,free,forall_const,bel,true_and,Bool.false_eq_true,↓reduceIte] at h <;>
    grind only

theorem conj_slots (i) (h : conj.free false i) : i = 6 ∨ i = 8 ∨ i = 10 := by
  have p := Pure.pair_slots 10 11 12 i
  have l := Pure.entry_slots 6 11 8 i
  have r := Pure.entry_slots 6 12 8 i
  simp only [conj,free,forall_const] at h
  grind only

theorem some_slots (i) (h : someValue.free false i) :
    i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 8 ∨ i = 10 := by
  have p := Val.append_slots 8 11 12 i
  have l := Pure.entry_slots 6 10 12 i
  simp only [someValue,bel,free,true_and,forall_const] at h
  grind only

theorem clause_slots (i) (h : clause.free false i) :
    i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  simp only [clause,alt,free,forall_const] at h
  have a := atom_slots false i
  have b := atom_slots true i
  have c := Pure.entry_slots 6 10 8 i
  have d := conj_slots i
  have e := some_slots i
  have f := Parse.node_slots 7 9 0 10 i
  have g := Parse.node_slots 7 9 1 10 i
  have j := Parse.node_slots 7 9 2 10 i
  have k := Parse.node_slots 7 9 3 10 i
  have l := Parse.node_slots 7 9 4 10 i
  grind only

theorem admissible_slots (i) (h : admissible.free false i) :
    i = 5 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  have a := Parse.well_slots 7 9 i
  have b := Pure.length_slots 8 9 i
  simp only [admissible,bel,free,true_and] at h
  grind only

theorem row_slots (i) (h : row.free false i) : i = 4 ∨ i = 5 ∨ i = 6 := by
  have a := Val.domain_slots 4 5 i
  have b := Pure.pair_slots 10 7 8 i
  have c := admissible_slots i
  have d := Pure.entry_slots 6 7 8 i
  have e := clause_slots i
  simp only [row,clean,equations,iffF,Formula.all,Formula.imp,bel,free,true_and,forall_const] at h
  grind only

def checks : Checks where
  row := row
  params := params
  change := change
  rowPure := row_matrix
  paramsPure := params_matrix
  changePure := Val.append_matrix _ _ _
  rowSlots := row_slots
  paramsSlots := by
    intro i h
    have a := Pure.length_slots 13 16 i
    have b := Pure.succ_slots 16 17 i
    have c := Parse.well_slots 12 17 i
    simp only [params,free,forall_const] at h
    grind only
  changeSlots := by
    intro i h
    have l := Val.append_slots 13 14 15 i h
    grind only


section Semantics
variable (V)
def Atom (member : Bool) (p v : U) :=
  ∃ i j x y, Graph.Pair V p i j ∧ Graph.Entry V v i x ∧ Graph.Entry V v j y ∧
    (if member then Mem V x y else x = y)

def Conj (t p v : U) :=
  ∃ q r, Graph.Pair V p q r ∧ Graph.Entry V t q v ∧ Graph.Entry V t r v
def SomeValue (a d t p v : U) :=
  ∃ x w, Mem V x a ∧ Mem V w d ∧ Val.Append V v x w ∧ Graph.Entry V t p w
def Eval (a d t f v n : U) :=
  ∃ p, (Parse.Node V f n 0 p ∧ Atom V false p v) ∨
    (Parse.Node V f n 1 p ∧ Atom V true p v) ∨
    (Parse.Node V f n 2 p ∧ ¬Graph.Entry V t p v) ∨
    (Parse.Node V f n 3 p ∧ Conj V t p v) ∨
    (Parse.Node V f n 4 p ∧ SomeValue V a d t p v)
def Admissible (d f v n : U) := Mem V v d ∧ Graph.OnDomain V v n ∧ Parse.Well V f n
def RowTest (a d t : U) :=
  Val.Domain V a d ∧
  (∀ z, Mem V z t → ∃ f v n, Graph.Pair V z f v ∧ Admissible V d f v n) ∧
  (∀ f v n, Admissible V d f v n → (Graph.Entry V t f v ↔ Eval V a d t f v n))

def tests : Local U where
  row := RowTest V
  params _ _ f v := ∃ n m, Graph.OnDomain V v n ∧ Check.Succ V n m ∧ Parse.Well V f m
  change _ _ _ := Val.Append V
end Semantics


theorem atom_real (b : Bool) :
    (atom b).Real V D σ ζ ↔ Atom V b (σ 10) (σ 8) := by
  cases b <;> simp (disch := decide) only [atom,Atom,Real,Graph.pair_real,Graph.entry_real,
    bel,Mem,Bool.false_eq_true,↓reduceIte,update_self,update_of_ne]

theorem conj_real :
    conj.Real V D σ ζ ↔ Conj V (σ 6) (σ 10) (σ 8) := by
  simp (disch := decide) only [conj,Conj,Real,Graph.pair_real,Graph.entry_real,update_self,update_of_ne]

theorem some_real :
    someValue.Real V D σ ζ ↔ SomeValue V (σ 4) (σ 5) (σ 6) (σ 10) (σ 8) := by
  simp (disch := decide) only [someValue,SomeValue,Real,Val.append_real,bel,Mem,
    Graph.entry_real,update_self,update_of_ne]

theorem clause_real :
    clause.Real V D σ ζ ↔ Eval V (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) := by
  simp (disch := decide) only [clause,Eval,Real,real_alt,Parse.node_real,atom_real,conj_real,
    some_real,Graph.entry_real,update_self,update_of_ne]

theorem admissible_real :
    admissible.Real V D σ ζ ↔ Admissible V (σ 5) (σ 7) (σ 8) (σ 9) := by
  simp only [admissible,Admissible,Real,bel,Mem,Pure.length_real,Parse.well_real]

theorem row_real : row.Real V D σ ζ ↔ RowTest V (σ 4) (σ 5) (σ 6) := by
  simp (disch := decide) only [row,RowTest,Real,Val.domain_real,clean,equations,real_all,
    real_imp,real_iffF,Graph.entry_real,Graph.pair_real,admissible_real,clause_real,
    bel,Mem,update_self,update_of_ne]

theorem checked (V : ℕ → U → U → Prop) : Reads checks V (tests V) where
  row := row_real
  params := by
    intro D σ ζ
    change params.Real V D σ ζ ↔ _
    simp (disch := decide) only [params,tests,Real,Pure.length_real,Check.succ_real,
      Parse.well_real,update_self,update_of_ne]
  change := Val.append_real 13 14 15

theorem local_exact (V : ℕ → U → U → Prop) : localTests checks V = tests V := by
  have a := checked V
  unfold localTests tests
  congr 1
  · funext x d t
    exact propext (a.row (D := fun _ => True) (σ := fun j => if j = 4 then x else if j = 5 then d else t) (ζ := fun _ _ => False))
  · funext b w f p
    exact propext (a.params (D := fun _ => True) (σ := fun j => if j = 8 then b else if j = 9 then w else if j = 12 then f else p) (ζ := fun _ _ => False))
  · funext b w f p x q
    exact propext (a.change (D := fun _ => True) (σ := fun j => if j = 8 then b else if j = 9 then w else if j = 12 then f else if j = 13 then p else if j = 14 then x else q) (ζ := fun _ _ => False))

#print axioms checked
#print axioms local_exact

end OmegaY.PTO.Gap.Thin.Truth
