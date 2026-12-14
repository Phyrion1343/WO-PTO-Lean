import OneYTruth.Gap.TruthUnique

/-!
# Uniqueness and coherence of internal constructible histories

A disagreement between histories has an internally minimal index:
one can test directly for a record in the first graph missing from
the second graph. This is a bounded predicate, without a truth test
or a quantifier over levels. The Def, limit and Tarski clauses rebuild
the same record at that index. No external induction on the cutoff
or the codes of formulas in either table is required.
-/
namespace OmegaY.PTO.Gap.Thin.Levels
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {η θ g k a b v w t s i j z u : U}

theorem Through.ord (o : Head.Ord V η) (e : Through V η i) : Head.Ord V i := by
  rcases e with m|rfl
  · exact ⟨o.2 _ m,fun x h => o.2 _ (o.1 _ m _ h)⟩
  exact o

theorem Through.down (o : Head.Ord V η) (e : Through V η i) (m : Mem V j i) :
    Mem V j η := by
  rcases e with h|rfl
  · exact o.1 _ h _ m
  exact m

theorem Through.trans (o : Head.Ord V η) (e : Through V η i) (f : Through V i j) :
    Through V η j := by
  rcases f with m|rfl
  · exact .inl (e.down o m)
  exact e

theorem Triple.same (H : HeadData V) (l : Triple V z i a v t)
    (r : Triple V u i a v t) : z = u := by
  obtain ⟨_,_,p,q,h⟩ := l
  obtain ⟨_,_,p',q',h'⟩ := r
  obtain rfl := Val.Bounded.pair_unique H h h'
  obtain rfl := Val.Bounded.pair_unique H q q'
  exact Val.Bounded.pair_unique H p p'

theorem Triple.unique (l : Triple V z i a v t) (r : Triple V z j b w s) :
    i = j ∧ a = b ∧ v = w ∧ t = s := by
  obtain ⟨_,_,p,q,h⟩ := l
  obtain ⟨_,_,p',q',h'⟩ := r
  obtain ⟨e,rfl⟩ := p.injective p'
  obtain ⟨f,rfl⟩ := q.injective q'
  exact ⟨e,f,h.injective h'⟩

def Points (V : ℕ → U → U → Prop) (z i : U) := ∀ q, Mem V q z → Mem V i q

theorem Triple.points (p : Triple V z i a v t) : Points V z i := by
  obtain ⟨_,_,h,_⟩ := p
  exact fun _ => h.shared

theorem Triple.key (p : Triple V z i a v t) (e : Points V z j) : j = i := by
  obtain ⟨_,_,⟨q,_,r,_,l⟩,_⟩ := p
  exact ((r j).mp (e _ ((l q).mpr (.inl rfl)))).elim id id

theorem Def.subset {L : Local U} (H : HeadData V) (l : Def V L a b w s)
    (r : Def V L v b w s) {x : U} (m : Mem V x a) : Mem V x v := by
  obtain ⟨f,p,g,e⟩ := l.1 _ m
  obtain ⟨y,z,q⟩ := r.2 f p g
  obtain rfl := Check.ext H x y fun u => (e u).trans (q u).symm
  exact z

theorem Def.unique {L : Local U} (H : HeadData V) (l : Def V L a b w s)
    (r : Def V L v b w s) : a = v :=
  Check.ext H _ _ fun _ => ⟨l.subset H r,r.subset H l⟩

namespace History

abbrev Runs (V : ℕ → U → U → Prop) (η g a : U) := History V (Truth.tests V) η g a
def Same (V : ℕ → U → U → Prop) (g k i : U) :=
  ∀ x d p, Row V g i x d p ↔ Row V k i x d p

theorem next_level (H : HeadData V) (l : Runs V η g z) (r : Runs V θ k u)
    (p : Row V g i a v t) (q : Row V k i b w s)
    (old : ∀ j, Mem V j i → Same V g k j) : a = b := by
  obtain ⟨m,_,_,e,h,d⟩ := l.2.2.2.1 _ _ _ _ p
  obtain ⟨_,_,_,f,y,c⟩ := r.2.2.2.1 _ _ _ _ q
  by_cases empty : Vacant V i
  · exact Check.ext H _ _ fun _ => iff_of_false (e empty _) (f empty _)
  by_cases pred : ∃ j, Before V j i
  · obtain ⟨j,n⟩ := pred
    obtain ⟨x,o,t',a'⟩ := l.2.2.1 _ (.inl (m.down l.1 n.1))
    exact (d j n _ _ _ a').unique H (c j n _ _ _ ((old _ n.1 _ _ _).mp a'))
  apply Check.ext H
  intro x
  rw [h ⟨empty,pred⟩ x,y ⟨empty,pred⟩ x]
  constructor
  · rintro ⟨j,m,b,w,s,z,g⟩
    exact ⟨j,m,b,w,s,(old _ m _ _ _).mp z,g⟩
  rintro ⟨j,m,b,w,s,z,g⟩
  exact ⟨j,m,b,w,s,(old _ m _ _ _).mpr z,g⟩

theorem next_row (H : HeadData V) (l : Runs V η g z) (r : Runs V θ k u)
    (p : Row V g i a v t) (q : Row V k i b w s)
    (old : ∀ j, Mem V j i → Same V g k j) : a = b ∧ v = w ∧ t = s := by
  obtain rfl := next_level H l r p q old
  exact ⟨rfl,Truth.row_unique H (l.2.2.2.1 _ _ _ _ p).2.2.1
    (r.2.2.2.1 _ _ _ _ q).2.2.1⟩

def Missing (V : ℕ → U → U → Prop) (g k i : U) :=
  ∃ z, Mem V z g ∧ ¬Mem V z k ∧ Points V z i

theorem same_of_not_missing (l : Runs V η g z) (r : Runs V θ k u)
    (m : Through V η i) (h : ¬ Missing V g k i) : Same V g k i := by
  have forward : ∀ x d p, Row V g i x d p → Row V k i x d p := by
    rintro _ _ _ ⟨y,f,p⟩
    exact ⟨y,Classical.byContradiction (fun e => h ⟨y,f,e,p.points⟩),p⟩
  intro x d p
  refine ⟨forward x d p,fun q => ?_⟩
  obtain ⟨b,w,s,t⟩ := l.2.2.1 _ m
  obtain ⟨rfl,rfl,rfl⟩ := (r.2.2.2.1 _ _ _ _ q).2.1 _ _ _ (forward _ _ _ t)
  exact t

theorem no_missing_step (H : HeadData V) (l : Runs V η g z) (r : Runs V θ k u)
    (m : Through V η i) (n : Through V θ i)
    (old : ∀ j, Mem V j i → ¬ Missing V g k j) : ¬ Missing V g k i := by
  rintro ⟨y,p,bad,e⟩
  obtain ⟨j,x,d,f,_,h⟩ := l.2.1 _ p
  obtain rfl := h.key e
  obtain ⟨b,w,s,q⟩ := r.2.2.1 _ n
  obtain ⟨rfl,rfl,rfl⟩ := next_row H l r (i := i) ⟨y,p,h⟩ q (fun j a =>
    same_of_not_missing l r (.inl (m.down l.1 a)) (old j a))
  obtain ⟨y',p',h'⟩ := q
  exact bad (h'.same H h ▸ p')


theorem minimal_missing (H : HeadData V) (o : Head.Ord V i) (h : Missing V g k i) :
    ∃ j, Through V i j ∧ Missing V g k j ∧ ∀ x, Mem V x j → ¬Missing V g k x := by
  by_cases ne : ∃ x, Mem V x i ∧ Missing V g k x
  · let p := bounded 8 9 (.and (.neg (bel 8 10)) (Val.Bounded.every 11 8 (bel 0 11)))
    have small : Matrix true p := .bd _ _ (by decide)
      (.both (.neg (.mem _ _)) (Val.Bounded.every_small (by decide) (.mem _ _)))
    have fr : ¬p.free false 2 := by simp [p,bounded,Val.Bounded.every,bel,free]
    let σ := update (update (fun _ => i) 9 g) 10 k
    have read (x : U) : p.Real V (fun _ => True) (update σ 0 x) (fun _ _ => False) ↔
        Missing V g k x := by
      simp (disch := decide) only [p,σ,bounded,Val.Bounded.every_real,Real,bel,
        update_self,update_of_ne,Mem,Missing,Points]
    obtain ⟨j,m,b,f⟩ := _root_.OmegaY.PTO.Gap.Thin.Canonical.minimum H p small fr σ (Missing V g k) read (by
      simpa (disch := decide) only [σ,update_of_ne] using ne)
    simp (disch := decide) only [σ,update_of_ne] at m f
    exact ⟨j,.inl m,b,fun x l => f _ l (o.1 _ m _ l)⟩
  exact ⟨i,.inr rfl,h,fun x l e => ne ⟨x,l,e⟩⟩

theorem no_missing (H : HeadData V) (l : Runs V η g z) (r : Runs V θ k u)
    (m : Through V η i) (n : Through V θ i) : ¬ Missing V g k i := by
  intro h
  obtain ⟨j,t,b,f⟩ := minimal_missing H (m.ord l.1) h
  exact no_missing_step H l r (m.trans l.1 t) (n.trans r.1 t) f b

/-- The levels, valuation domains and full truth sets agree throughout
the common initial segment of any two internal histories. -/
theorem coherent (H : HeadData V) (l : Runs V η g z) (r : Runs V θ k u)
    (m : Through V η i) (n : Through V θ i) : Same V g k i :=
  same_of_not_missing l r m (no_missing H l r m n)

theorem extend (H : HeadData V) (l : Runs V η g z) (r : Runs V θ k u)
    (e : Through V θ η) (x : U) (m : Mem V x g) : Mem V x k := by
  obtain ⟨i,a,v,t,p,d⟩ := l.2.1 _ m
  exact Classical.byContradiction fun b =>
    no_missing H l r p (e.trans r.1 p) ⟨x,m,b,d.points⟩

theorem unique (H : HeadData V) (l : Runs V η g z) (r : Runs V η k u) :
    g = k ∧ z = u := by
  have e : Through V η η := .inr rfl
  obtain rfl := Check.ext H _ _ fun x => ⟨extend H l r e x,extend H r l e x⟩
  obtain ⟨v,t,p⟩ := l.2.2.2.2
  obtain ⟨w,s,q⟩ := r.2.2.2.2
  exact ⟨rfl,((l.2.2.2.1 _ _ _ _ p).2.1 _ w s q).1.symm⟩

#print axioms coherent
#print axioms unique

end History
end OmegaY.PTO.Gap.Thin.Levels
