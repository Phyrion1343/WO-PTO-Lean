import OneYTruth.Gap.HistoryNameOrd

/-!
# Comparing a background Tarski relation with an object table

The background truth relation need not be an object of the target.
For a single parse tree we use just the set of nodes on which two
given truth predicates disagree. This separation can take place
in the background as well, using the corresponding descent property.
No class induction axiom for the target is needed.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct Parse Truth Levels.History
variable {W : Type} {T : ℕ → W → W → Prop}
  {G : HeadData T} {a d t f v n p z b : W} {R S : W → W → Prop}

def Eval (T : ℕ → W → W → Prop) (a : W) (R : W → W → Prop) (f v n : W) :=
  ∃ p, (Node T f n 0 p ∧ Atom T false p v) ∨
    (Node T f n 1 p ∧ Atom T true p v) ∨
    (Node T f n 2 p ∧ ¬R p v) ∨
    (Node T f n 3 p ∧ ∃ i j, Graph.Pair T p i j ∧ R i v ∧ R j v) ∨
    (Node T f n 4 p ∧ ∃ x w, Mem T x a ∧ Val.Append T v x w ∧ R p w)

def Correct (T : ℕ → W → W → Prop) (a : W) (R : W → W → Prop) :=
  ∀ f v n, Well T f n → Graph.OnDomain T v n → Val.FunctionTo T a v →
    (R f v ↔ Eval T a R f v n)

def Agree (T : ℕ → W → W → Prop) (a : W) (R S : W → W → Prop) (f : W) :=
  ∀ v n, Graph.OnDomain T v n → Arity T f n → Val.FunctionTo T a v → (R f v ↔ S f v)

theorem Agree.rev (h : Agree T a R S f) : Agree T a S R f :=
  fun _ _ l p q => (h _ _ l p q).symm

theorem table_correct (G : HeadData T) (r : RowTest T a d t) :
    Correct T a (Graph.Entry T t) := by
  intro f v n w l h
  rw [r.2.2 _ _ _ ⟨(r.1.1 _).mpr h,l,w⟩]
  refine exists_congr fun p => or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_))))
  exact ⟨fun ⟨x,u,m,_,q,s⟩ => ⟨x,u,m,q,s⟩,fun ⟨x,u,m,q,s⟩ =>
    ⟨x,u,m,(r.1.1 _).mpr (append_to G h m q),q,s⟩⟩

theorem Eval.move (G : HeadData T) (g : Good T b f)
    (l : Graph.OnDomain T v n) (q : Val.FunctionTo T a v)
    (four : ∀ u, Mem T u b → Parse.Descent.Path T 4 f u → Agree T a R S u)
    (six : ∀ u, Mem T u b → Parse.Descent.Path T 6 f u → Agree T a R S u)
    (e : Eval T a R f v n) : Eval T a S f v n := by
  obtain ⟨p,h⟩ := e
  refine ⟨p,?_⟩
  rcases h with h|h|⟨k,r⟩|⟨k,i,j,r,u,w⟩|⟨k,x,y,m,h,r⟩
  · exact .inl h
  · exact .inr (.inl h)
  · have c : Child T b n p := g.args G k
    exact .inr (.inr (.inl ⟨k,fun t => r ((four _ c.1 (k.down (i := 0) rfl)
      _ _ l c.2 q).mpr t)⟩))
  · have c : Fork T b n p := g.args G k
    obtain ⟨i',j',r',u',w'⟩ := c
    obtain ⟨rfl,rfl⟩ := r.injective r'
    exact .inr (.inr (.inr (.inl ⟨k,i,j,r,
      (six _ u'.1 (k.down (i := 2) (Parse.Descent.below (k := 0) r (.inl rfl) rfl))
        _ _ l u'.2 q).mp u,
      (six _ w'.1 (k.down (i := 2) (Parse.Descent.below (k := 0) r (.inr rfl) rfl))
        _ _ l w'.2 q).mp w⟩)))
  have c : Quant T b n p := g.args G k
  obtain ⟨z,s,u,b⟩ := c
  have hy := append_to G q m h
  obtain ⟨o,_,d,_⟩ := append_to G q m h
  obtain rfl := Check.ext G o z fun v => (h.length G l d v).trans (s v).symm
  exact .inr (.inr (.inr (.inr ⟨k,x,y,m,h,
    (four _ u (k.down (i := 0) rfl) _ _ d b hy).mp r⟩)))

def Differences (T : ℕ → W → W → Prop) (a : W) (R S : W → W → Prop) :=
  ∀ b, Tree T b → (∃ f, Mem T f b ∧ ¬Agree T a R S f) →
    ∃ f, Mem T f b ∧ ¬Agree T a R S f ∧
      (∀ u, Mem T u b → Parse.Descent.Path T 4 f u → Agree T a R S u) ∧
      (∀ u, Mem T u b → Parse.Descent.Path T 6 f u → Agree T a R S u)

theorem Differences.of_sep (G : HeadData T)
    (sep : ∀ b, Tree T b → ∃ s, ∀ f, Mem T f s ↔ Mem T f b ∧ ¬Agree T a R S f) :
    Differences T a R S := by
  rintro b tr ⟨x,m,no⟩
  obtain ⟨s,h⟩ := sep b tr
  by_contra fail
  apply Parse.Descent.no_descent G s ⟨_,(h _).mpr ⟨m,no⟩⟩
  intro f l
  by_contra e
  obtain ⟨y,n⟩ := (h _).mp l
  exact fail ⟨_,y,n,
    fun u i d => Classical.byContradiction fun r => e (.inl ⟨u,(h _).mpr ⟨i,r⟩,d⟩),
    fun u i d => Classical.byContradiction fun r => e (.inr ⟨u,(h _).mpr ⟨i,r⟩,d⟩)⟩

theorem correct_agree (G : HeadData T) (r : Correct T a R) (s : Correct T a S)
    (min : Differences T a R S) (w : Well T f n) : Agree T a R S f := by
  obtain ⟨_,b,m,tr⟩ := w
  by_contra fail
  obtain ⟨g,u,no,four,six⟩ := min b tr ⟨f,m,fail⟩
  apply no
  intro v l d p q
  have t : Well T g l := ⟨p,b,u,tr⟩
  rw [r _ _ _ t d q,s _ _ _ t d q]
  exact ⟨Eval.move G (tr _ u) d q four six,
    Eval.move G (tr _ u) d q (fun _ y z => (four _ y z).rev) (fun _ y z => (six _ y z).rev)⟩

def Legal (T : ℕ → W → W → Prop) (a f v : W) :=
  Val.FunctionTo T a v ∧ ∃ n m, Graph.OnDomain T v n ∧ Check.Succ T n m ∧ Well T f m

theorem legal_iff (d' : Val.Domain T a d) :
    Legal T a f v ↔ Levels.Legal T (tests T) a d f v :=
  and_congr (d'.1 _).symm Iff.rfl

def Select (T : ℕ → W → W → Prop) (R : W → W → Prop) (f v z : W) :=
  ∃ y, Val.Append T v z y ∧ R f y

theorem select_iff (G : HeadData T) (r : Correct T a R) (s : RowTest T a d t)
    (min : Differences T a R (Graph.Entry T t)) (l : Legal T a f v) (m : Mem T z a) :
    Select T R f v z ↔ ∃ y, Mem T y d ∧ Val.Append T v z y ∧ Graph.Entry T t f y := by
  obtain ⟨q,n,b,h,p,w⟩ := l
  have eq := correct_agree G r (table_correct G s) min w
  constructor
  · rintro ⟨y,h',e⟩
    have a' := append_to G q m h'
    have u := (s.1.1 _).mpr a'
    exact ⟨y,u,h',(eq _ _ (push_length G s u h p h') w.1 a').mp e⟩
  rintro ⟨y,u,h',e⟩
  exact ⟨y,h',(eq _ _ (push_length G s u h p h') w.1 ((s.1.1 _).mp u)).mpr e⟩

#print axioms Differences.of_sep
#print axioms select_iff
end OmegaY.PTO.Gap.Thin.HeadClock
