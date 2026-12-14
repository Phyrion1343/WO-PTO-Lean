import OneYTruth.Gap.Numerals

/-!
# Internal finite valuations without numerical markers

Finite means belonging to every inductive set. On a model with a
least inductive set this agrees with its own numbers, including any
nonstandard ones. An assignment is a Kuratowski graph whose domain
is an internal number. Each extension carries the new ordered pair.
-/
namespace OmegaY.PTO.Gap.Thin.Val
open OneY.PairPTO.ACA.Second Reduct Function Formula
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {σ : ℕ → U} {ζ : ℕ → U → Prop}

def empty (a : ℕ) : Formula := .all (a+1) (.neg (bel (a+1) a))

def inductiveObj (a : ℕ) : Formula :=
  let x := a+1
  let y := a+2
  .and (.ex x (.and (bel x a) (empty x)))
    (.all x (.imp (bel x a) (.ex y (.and (bel y a) (Check.succOf x y)))))

def finite (n : ℕ) : Formula := .all (n+1) (.imp (inductiveObj (n+1)) (bel n (n+1)))

def functionTo (a f : ℕ) : Formula :=
  let n := a+f+1
  let i := n+1
  let y := n+2
  .ex n (.and (finite n) (.and (Graph.onDomain f n)
    (.all i (.all y (.imp (Graph.entry f i y) (bel y a))))))

def append (v x w : ℕ) : Formula :=
  let n := v+x+w+1
  let z := n+1
  .ex n (.and (finite n) (.and (Graph.onDomain v n)
    (.and (.ex z (.and (bel z w) (Graph.pair z n x)))
      (.all z (iffF (bel z w) (alt (bel z v) (Graph.pair z n x)))))))

def domain (a v : ℕ) : Formula :=
  let f := a+v+1
  let x := f+1
  let w := f+2
  .and (.all f (iffF (bel f v) (functionTo a f)))
    (.and (.ex f (.and (bel f v) (empty f)))
      (.all f (.imp (bel f v) (.all x (.imp (bel x a)
        (.ex w (.and (bel w v) (append f x w))))))))

section Semantics
variable (V)

def Empty (a : U) := ∀ x, ¬ Mem V x a
def Finite (n : U) := ∀ a, Head.Inductive V a → Mem V n a
def FunctionTo (a f : U) :=
  ∃ n, Finite V n ∧ Graph.OnDomain V f n ∧ ∀ i y, Graph.Entry V f i y → Mem V y a
def Append (v x w : U) :=
  ∃ n, Finite V n ∧ Graph.OnDomain V v n ∧
    (∃ z, Mem V z w ∧ Graph.Pair V z n x) ∧
    ∀ z, Mem V z w ↔ Mem V z v ∨ Graph.Pair V z n x
def Domain (a v : U) :=
  (∀ f, Mem V f v ↔ FunctionTo V a f) ∧ (∃ f, Mem V f v ∧ Empty V f) ∧
    ∀ f, Mem V f v → ∀ x, Mem V x a → ∃ w, Mem V w v ∧ Append V f x w

end Semantics

theorem empty_real (a : ℕ) :
    (empty a).Real V D σ ζ ↔ Empty V (σ a) := by
  simp (disch := omega) only [empty,Empty,real_all,Real,bel,Mem,update_self,update_of_ne]

theorem inductive_real (a : ℕ) :
    (inductiveObj a).Real V D σ ζ ↔ Head.Inductive V (σ a) := by
  simp (disch := omega) only [inductiveObj,Head.Inductive,real_all,real_imp,Real,bel,
    Mem,empty_real,Empty,Check.succ_real,Check.Succ,update_self,update_of_ne]

theorem finite_real (n : ℕ) : (finite n).Real V D σ ζ ↔ Finite V (σ n) := by
  simp (disch := omega) only [finite,Finite,real_all,real_imp,Real,bel,Mem,
    inductive_real,update_self,update_of_ne]

theorem finite_iff (h : HeadData V) (n : U) : Finite V n ↔ NatObj V n := by
  rw [h.numbers]
  exact ⟨fun k => k h.omega h.least.1,fun p a ha => h.least.2 a ha n p⟩

theorem functionTo_real (a f : ℕ) :
    (functionTo a f).Real V D σ ζ ↔ FunctionTo V (σ a) (σ f) := by
  simp (disch := omega) only [functionTo,FunctionTo,Real,real_imp,real_all,bel,Mem,
    Graph.onDomain_real,Graph.entry_real,finite_real,update_self,update_of_ne]

theorem append_real (v x w : ℕ) :
    (append v x w).Real V D σ ζ ↔ Append V (σ v) (σ x) (σ w) := by
  simp (disch := omega) only [append,Append,Real,real_all,real_alt,real_iffF,bel,Mem,
    Graph.onDomain_real,Graph.pair_real,finite_real,update_self,update_of_ne]

theorem domain_real (a v : ℕ) :
    (domain a v).Real V D σ ζ ↔ Domain V (σ a) (σ v) := by
  simp (disch := omega) only [domain,Domain,real_imp,real_iffF,real_all,Real,bel,
    Mem,empty_real,functionTo_real,append_real,update_self,update_of_ne]

section Syntax
variable {p q : Formula}

theorem imp_matrix (h : Matrix false p) (k : Matrix false q) : Matrix false (.imp p q) :=
  .neg (.both h (.neg k))

theorem alt_matrix (h : Matrix false p) (k : Matrix false q) : Matrix false (alt p q) :=
  .neg (.both (.neg h) (.neg k))

theorem iff_matrix (h : Matrix false p) (k : Matrix false q) : Matrix false (iffF p q) :=
  .both (imp_matrix h k) (imp_matrix k h)

theorem ex_matrix (i : ℕ) (h : Matrix false p) : Matrix false (.ex i p) :=
  .exists' _ rfl h

theorem all_matrix (i : ℕ) (h : Matrix false p) : Matrix false (.all i p) :=
  .neg (.exists' _ rfl (.neg h))

theorem double_matrix (z x y : ℕ) : Matrix false (Graph.double z x y) :=
  all_matrix _ (iff_matrix (.mem _ _) (imp_matrix (.neg (.eq _ _)) (.eq _ _)))

theorem pair_matrix (z x y : ℕ) : Matrix false (Graph.pair z x y) :=
  ex_matrix _ (ex_matrix _ (.both (double_matrix _ _ _)
    (.both (double_matrix _ _ _) (double_matrix _ _ _))))

theorem entry_matrix (f x y : ℕ) : Matrix false (Graph.entry f x y) :=
  ex_matrix _ (.both (.mem _ _) (pair_matrix _ _ _))

theorem onDomain_matrix (f n : ℕ) : Matrix false (Graph.onDomain f n) :=
  .both (all_matrix _ (imp_matrix (.mem _ _)
    (ex_matrix _ (ex_matrix _ (.both (.mem _ _) (pair_matrix _ _ _))))))
    (all_matrix _ (imp_matrix (.mem _ _) (ex_matrix _ (.both (entry_matrix _ _ _)
      (all_matrix _ (imp_matrix (entry_matrix _ _ _) (.eq _ _)))))))

theorem empty_matrix (a : ℕ) : Matrix false (empty a) :=
  all_matrix _ (.neg (.mem _ _))

theorem succ_matrix (x y : ℕ) : Matrix false (Check.succOf x y) :=
  all_matrix _ (iff_matrix (.mem _ _) (alt_matrix (.mem _ _) (.eq _ _)))

theorem inductive_matrix (a : ℕ) : Matrix false (inductiveObj a) :=
  .both (ex_matrix _ (.both (.mem _ _) (empty_matrix _)))
    (all_matrix _ (imp_matrix (.mem _ _) (ex_matrix _ (.both (.mem _ _) (succ_matrix _ _)))))

theorem finite_matrix (n : ℕ) : Matrix false (finite n) :=
  all_matrix _ (imp_matrix (inductive_matrix _) (.mem _ _))

theorem functionTo_matrix (a f : ℕ) : Matrix false (functionTo a f) :=
  ex_matrix _ (.both (finite_matrix _) (.both (onDomain_matrix _ _)
    (all_matrix _ (all_matrix _ (imp_matrix (entry_matrix _ _ _) (.mem _ _))))))

theorem append_matrix (v x w : ℕ) : Matrix false (append v x w) :=
  ex_matrix _ (.both (finite_matrix _) (.both (onDomain_matrix _ _)
    (.both (ex_matrix _ (.both (.mem _ _) (pair_matrix _ _ _)))
      (all_matrix _ (iff_matrix (.mem _ _) (alt_matrix (.mem _ _) (pair_matrix _ _ _)))))))

theorem domain_matrix (a v : ℕ) : Matrix false (domain a v) :=
  .both (all_matrix _ (iff_matrix (.mem _ _) (functionTo_matrix _ _)))
    (.both (ex_matrix _ (.both (.mem _ _) (empty_matrix _)))
      (all_matrix _ (imp_matrix (.mem _ _) (all_matrix _ (imp_matrix (.mem _ _)
        (ex_matrix _ (.both (.mem _ _) (append_matrix _ _ _))))))))

end Syntax

private theorem double_uses (z x y i : ℕ) :
    (Graph.double z x y).free false i ↔ i = z ∨ i = x ∨ i = y := by
  simp [Graph.double,Graph.both,Graph.either,Formula.all,Formula.imp,free]
  omega

private theorem pair_uses (z x y i : ℕ) :
    (Graph.pair z x y).free false i ↔ i = z ∨ i = x ∨ i = y := by
  simp [Graph.pair,free,double_uses]
  omega

private theorem entry_uses (f x y i : ℕ) :
    (Graph.entry f x y).free false i ↔ i = f ∨ i = x ∨ i = y := by
  simp [Graph.entry,free,pair_uses]
  omega

private theorem graph_uses (f n i : ℕ) :
    (Graph.onDomain f n).free false i ↔ i = f ∨ i = n := by
  simp [Graph.onDomain,Graph.clean,Graph.uniqueAt,Formula.all,Formula.imp,free,
    pair_uses,entry_uses]
  omega

private theorem empty_uses (a i : ℕ) : (empty a).free false i ↔ i = a := by
  simp [empty,Formula.all,bel,free]
  omega

private theorem succ_uses (x y i : ℕ) :
    (Check.succOf x y).free false i ↔ i = x ∨ i = y := by
  simp [Check.succOf,iffF,alt,Formula.all,Formula.imp,bel,free]
  omega

private theorem inductive_uses (a i : ℕ) :
    (inductiveObj a).free false i ↔ i = a := by
  simp [inductiveObj,Formula.all,Formula.imp,bel,free,empty_uses,succ_uses]
  omega

private theorem finite_uses (n i : ℕ) :
    (finite n).free false i ↔ i = n := by
  simp [finite,Formula.all,Formula.imp,bel,free,inductive_uses]
  omega

private theorem functionTo_uses (a f i : ℕ) :
    (functionTo a f).free false i ↔ i = a ∨ i = f := by
  simp [functionTo,Formula.all,Formula.imp,bel,free,finite_uses,graph_uses,entry_uses]
  omega

private theorem append_uses (v x w i : ℕ) :
    (append v x w).free false i ↔ i = v ∨ i = x ∨ i = w := by
  simp [append,Formula.all,Formula.imp,iffF,alt,bel,free,
    finite_uses,graph_uses,pair_uses]
  omega

theorem pair_slots (z x y : ℕ) : ∀ i, (Graph.pair z x y).free false i → i = z ∨ i = x ∨ i = y :=
  fun i => (pair_uses z x y i).mp

theorem entry_slots (f x y : ℕ) : ∀ i, (Graph.entry f x y).free false i → i = f ∨ i = x ∨ i = y :=
  fun i => (entry_uses f x y i).mp

theorem onDomain_slots (f n : ℕ) : ∀ i, (Graph.onDomain f n).free false i → i = f ∨ i = n :=
  fun i => (graph_uses f n i).mp

theorem finite_slots (n : ℕ) : ∀ i, (finite n).free false i → i = n :=
  fun i => (finite_uses n i).mp

theorem append_slots (v x w : ℕ) :
    ∀ i, (append v x w).free false i → i = v ∨ i = x ∨ i = w :=
  fun i => (append_uses v x w i).mp

theorem domain_slots (a v : ℕ) : ∀ i, (domain a v).free false i → i = a ∨ i = v := by
  intro i
  simp [domain,Formula.all,Formula.imp,iffF,bel,free,empty_uses,functionTo_uses,append_uses]
  omega


section GraphLaws
variable {a v x w n m i y : U}

/-- Two candidate length objects have the very same members. -/
theorem same_length (h : HeadData V) (f : Graph.OnDomain V v n)
    (g : Graph.OnDomain V v m) : n = m := by
  apply Check.ext h
  intro z
  constructor
  · intro l
    obtain ⟨_,e,_⟩ := f.2 z l
    exact g.domain e
  · intro l
    obtain ⟨_,e,_⟩ := g.2 z l
    exact f.domain e

/-- Reading a successful extension gives exactly the original entries
and the pair at the old length. There is no standardness assumption on
that index. -/
theorem Append.entry (h : HeadData V) (step : Append V v x w)
    (len : Graph.OnDomain V v n) :
    Graph.Entry V w i y ↔ Graph.Entry V v i y ∨ i = n ∧ y = x := by
  obtain ⟨t,_,old,⟨u,m,d⟩,eq⟩ := step
  obtain rfl := same_length h len old
  constructor
  · rintro ⟨z,mem,p⟩
    rcases (eq z).mp mem with prev | new
    · exact .inl ⟨z,prev,p⟩
    · exact .inr (p.injective new)
  · rintro (⟨z,mem,p⟩|⟨rfl,rfl⟩)
    · exact ⟨z,(eq z).mpr (.inl mem),p⟩
    · exact ⟨u,m,d⟩

theorem Append.unique (h : HeadData V) {w' : U}
    (f : Append V v x w) (g : Append V v x w') : w = w' := by
  obtain ⟨n,_,a,_,s⟩ := f
  obtain ⟨m,_,b,_,t⟩ := g
  obtain rfl := same_length h a b
  exact Check.ext h w w' fun z => (s z).trans (t z).symm

theorem Append.length (h : HeadData V) (step : Append V v x w)
    (before : Graph.OnDomain V v n) (after : Graph.OnDomain V w m) :
    Check.Succ V n m := by
  intro z
  constructor
  · intro mem
    obtain ⟨y,e,_⟩ := after.2 z mem
    rcases (step.entry h before).mp e with p|⟨p,_⟩
    · exact .inl (before.domain p)
    · exact .inr p
  · rintro (l|rfl)
    · obtain ⟨y,e,_⟩ := before.2 z l
      exact after.domain ((step.entry h before).mpr (.inl e))
    · exact after.domain ((step.entry h before).mpr (.inr ⟨rfl,rfl⟩))

theorem Domain.push (h : HeadData V) (c : Domain V a w) (vIn : Mem V v w)
    (len : Graph.OnDomain V v n) (xIn : Mem V x a) :
    ∃ v' m, Mem V v' w ∧ Append V v x v' ∧ Graph.OnDomain V v' m ∧
      Finite V m ∧ Check.Succ V n m ∧ Graph.Entry V v' n x ∧
      ∀ i y, Graph.Entry V v i y → Graph.Entry V v' i y := by
  obtain ⟨v',e,p⟩ := c.2.2 _ vIn x xIn
  obtain ⟨m,num,g,_⟩ := (c.1 _).mp e
  exact ⟨v',m,e,p,g,num,p.length h len g,(p.entry h len).mpr (.inr ⟨rfl,rfl⟩),
    fun i y k => (p.entry h len).mpr (.inl k)⟩

end GraphLaws
#print axioms Append.entry
#print axioms Append.unique
#print axioms Domain.push
#print axioms finite_iff
#print axioms finite_real
#print axioms append_real
#print axioms domain_real
#print axioms finite_matrix
#print axioms append_matrix
#print axioms domain_matrix
#print axioms finite_slots
#print axioms append_slots
#print axioms domain_slots

end OmegaY.PTO.Gap.Thin.Val
