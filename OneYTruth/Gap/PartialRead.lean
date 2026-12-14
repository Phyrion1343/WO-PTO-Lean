import OneYTruth.Gap.PartialAbsolute

/-!
# Pure formulas for the local Tarski construction

Free slots 0, 8 and 9 are the queried object and the parameters a,d.
The growth test has just one parameter, a nested ordered pair encoding
a,d,t,f. This keeps the level comprehension bound fixed.
-/
namespace OmegaY.PTO.Gap.Thin.Truth.Partial
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
variable {U : Type} {V : ℕ → U → U → Prop} {σ : ℕ → U}
  {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop} {a d f t b z c : U}

def validAt : Formula :=
  .and (bel 8 5) (.and (Pure.length 8 9) (arity 7 9))

def check : Formula :=
  .and (.all 7 (.imp (bel 7 20) (valid 20 7))) (.and
    (.all 10 (.imp (bel 10 6) (.ex 7 (.ex 8 (.ex 9
      (.and (Graph.pair 10 7 8) (.and (bel 7 20) validAt)))))))
    (.all 7 (.all 8 (.all 9 (.imp (bel 7 20)
      (.imp validAt (iffF (Graph.entry 6 7 8) clause)))))))

def localTest (q : Formula) : Formula :=
  .ex 4 (.and (.eq 4 8) (.ex 5 (.and (.eq 5 9)
    (.ex 20 (.ex 6 (.and q check))))))

def testNode := localTest (bel 0 20)
def testPair := localTest (bel 0 6)

def growth : Formula :=
  alt (bel 0 6) (.ex 8 (.ex 9 (.and (Graph.pair 0 7 8) (.and validAt clause))))

def grow : Formula :=
  .ex 20 (.ex 21 (.and (Graph.pair 8 20 21)
    (.ex 4 (.ex 5 (.ex 6 (.ex 7 (.and (Graph.pair 20 4 5)
      (.and (Graph.pair 21 6 7) growth))))))))

def Code (V : ℕ → U → U → Prop) (c a d t f : U) :=
  ∃ x y, Graph.Pair V c x y ∧ Graph.Pair V x a d ∧ Graph.Pair V y t f

def Next (V : ℕ → U → U → Prop) (a d t f z : U) :=
  Mem V z t ∨ ∃ v n, Graph.Pair V z f v ∧ ValidAt V d f v n ∧ Eval V a d t f v n

theorem validAt_matrix : Matrix false validAt :=
  .both (.mem _ _) (.both (Pure.length_matrix _ _) (arity_matrix _ _))

theorem check_matrix : Matrix false check :=
  .both (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (valid_matrix _ _))) (.both
    (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.exists' _ rfl (.exists' _ rfl
      (.exists' _ rfl (.both (Pure.pair_matrix _ _ _) (.both (.mem _ _) validAt_matrix)))))))
    (Val.all_matrix _ (Val.all_matrix _ (Val.all_matrix _ (Val.imp_matrix (.mem _ _)
      (Val.imp_matrix validAt_matrix (Val.iff_matrix (Pure.entry_matrix _ _ _) clause_matrix)))))))

theorem local_matrix {q : Formula} (m : Matrix false q) : Matrix false (localTest q) :=
  .exists' _ rfl (.both (.eq _ _) (.exists' _ rfl (.both (.eq _ _)
    (.exists' _ rfl (.exists' _ rfl (.both m check_matrix))))))

theorem node_matrix : Matrix false testNode := local_matrix (.mem _ _)
theorem pair_matrix : Matrix false testPair := local_matrix (.mem _ _)

theorem growth_matrix : Matrix false growth :=
  Val.alt_matrix (.mem _ _) (.exists' _ rfl (.exists' _ rfl
    (.both (Pure.pair_matrix _ _ _) (.both validAt_matrix clause_matrix))))

theorem grow_matrix : Matrix false grow :=
  .exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
    (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
      (.both (Pure.pair_matrix _ _ _) (.both (Pure.pair_matrix _ _ _) growth_matrix))))))))

theorem validAt_real :
    validAt.Real V D σ ζ ↔ ValidAt V (σ 5) (σ 7) (σ 8) (σ 9) := by
  simp only [validAt,ValidAt,Real,bel,Mem,Pure.length_real,arity_real]

theorem check_real :
    check.Real V D σ ζ ↔ Part V (σ 4) (σ 5) (σ 20) (σ 6) := by
  simp (disch := decide) only [check,Part,Tree,Real,real_all,real_imp,real_iffF,
    validAt_real,valid_real,Graph.pair_real,Graph.entry_real,clause_real,
    bel,Mem,update_self,update_of_ne]

theorem testNode_real :
    testNode.Real V D σ ζ ↔ ∃ b t, Mem V (σ 0) b ∧ Part V (σ 8) (σ 9) b t := by
  simp (disch := decide) only [testNode,localTest,Real,check_real,bel,Mem,
    update_self,update_of_ne,exists_eq_left]

theorem testPair_real :
    testPair.Real V D σ ζ ↔ ∃ b t, Mem V (σ 0) t ∧ Part V (σ 8) (σ 9) b t := by
  simp (disch := decide) only [testPair,localTest,Real,check_real,bel,Mem,
    update_self,update_of_ne,exists_eq_left]

theorem growth_real :
    growth.Real V D σ ζ ↔ Next V (σ 4) (σ 5) (σ 6) (σ 7) (σ 0) := by
  simp (disch := decide) only [growth,Next,Real,real_alt,validAt_real,
    Graph.pair_real,clause_real,bel,Mem,update_self,update_of_ne]

theorem grow_real (h : Code V (σ 8) a d t f) :
    grow.Real V D σ ζ ↔ Next V a d t f (σ 0) := by
  obtain ⟨u,v,p,l,r⟩ := h
  simp (disch := decide) only [grow,Real,Graph.pair_real,growth_real,update_self,update_of_ne]
  constructor
  · rintro ⟨x,y,q,a',d',t',f',l',r',g⟩
    obtain ⟨rfl,rfl⟩ := p.injective q
    obtain ⟨rfl,rfl⟩ := l.injective l'
    obtain ⟨rfl,rfl⟩ := r.injective r'
    exact g
  exact fun g => ⟨u,v,p,a,d,t,f,l,r,g⟩

#print axioms check_real
#print axioms grow_real
end OmegaY.PTO.Gap.Thin.Truth.Partial
