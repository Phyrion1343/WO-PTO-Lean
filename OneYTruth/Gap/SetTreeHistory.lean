import OneYTruth.Gap.SetTreePool

/-!
# Existence of a full constructible history through every internal ordinal

All earlier rows are collected by separation from the common support.
A successor uses the set of definable subsets. A limit uses the union
of the earlier levels, whose elements have a common bound. The final
truth set is constructed over that level by strict set recursion.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

variable {r x y : Obj A}

theorem key (i a d t : Obj A) :
    Levels.Triple (V A) (record i a d t) i a d t := triple.mpr rfl

def Prior (c z : Obj A) := ∃ i a d t, mem i c ∧ Stage i a d t ∧ z = record i a d t

theorem prior_def (c : Obj A) : Property (Prior c) := by
  intro X Γ z a
  refine exObj ?_
  intro Y Δ π m i h
  refine exObj ?_
  intro Z Θ ρ n x k
  refine exObj ?_
  intro T Λ τ w d l
  refine exObj ?_
  intro S Ξ σ b t r
  let e := w.trans b
  let u := n.trans e
  let α := h.expr.comp u
  let β := k.expr.comp e
  let γ := l.expr.comp b
  exact (α.mem (Expr.const _ c)).and ((stage_def α β γ r.expr).and
    ((a.comp (m.trans u)).eq (α.pair (β.pair (γ.pair r.expr)))))

theorem earlier (ord : Head.Ord (V A) c) : ∃ g, ∀ z, mem z g ↔ Prior c z := by
  obtain ⟨b,k⟩ := pool ord
  obtain ⟨g,e⟩ := Property.separate (P := Prior c) (prior_def c) b
  refine ⟨g,fun z => (e _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,x,d,t,m,s,rfl⟩
  exact k _ m _ _ _ s

theorem union_level (ord : Head.Ord (V A) c) :
    ∃ a : Obj A, ∀ z, mem z a ↔ ∃ i, mem i c ∧ ∃ x d t, Stage i x d t ∧ mem z x := by
  obtain ⟨b,l⟩ := support c
  obtain ⟨u,s⟩ := elements l ord
  have p : Property (fun z => ∃ i, mem i c ∧ ∃ x d t, Stage i x d t ∧ mem z x) := by
    intro X Γ z a
    refine exObj ?_
    intro Y Δ π m i h
    refine (h.expr.mem (Expr.const _ c)).and (exObj ?_)
    intro Z Θ ρ n x k
    refine exObj ?_
    intro T Λ τ w d l
    refine exObj ?_
    intro S Ξ σ b t r
    let e := w.trans b
    let u := n.trans e
    exact (stage_def (h.expr.comp u) (k.expr.comp e) (l.expr.comp b) r.expr).and
      ((a.comp (m.trans u)).mem (k.expr.comp e))
  obtain ⟨a,e⟩ := p.separate u
  refine ⟨a,fun z => (e _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,m,x,d,t,q,r⟩
  exact s _ m _ _ _ q _ r

def Level (c a : Obj A) :=
  ((¬∃ i, Levels.Before (V A) i c) → ∀ z, mem z a ↔
    ∃ i, mem i c ∧ ∃ x d t, Stage i x d t ∧ mem z x) ∧
  ∀ i, Levels.Before (V A) i c → ∀ b d t, Stage i b d t →
    Levels.Def (V A) (tests (V A)) a b d t

theorem level (ord : Head.Ord (V A) c)
    (prev : ∀ i, mem i c → ∃ a d t, Stage i a d t) :
    ∃ a, Level c a := by
  by_cases p : ∃ i, Levels.Before (V A) i c
  · obtain ⟨i,h⟩ := p
    obtain ⟨b,d,t,r⟩ := prev i h.1
    obtain ⟨a,s⟩ := def_level b d t
    refine ⟨a,fun n => (n ⟨i,h⟩).elim,?_⟩
    intro j k b' d' t' r'
    have e : i = j := by
      rcases h.2 _ k.1 with z|z
      · rcases k.2 _ h.1 with v|v
        · exact (irrefl _ (ord.2 _ h.1 _ z _ v)).elim
        exact v
      exact z.symm
    subst j
    obtain ⟨rfl,rfl,rfl⟩ := r.unique r'
    exact s
  obtain ⟨a,k⟩ := union_level ord
  exact ⟨a,fun _ => k,fun i h => (p ⟨i,h⟩).elim⟩

theorem current (g₀ : ∀ z, mem z g ↔ Prior c z ∨ z = record c a d t) :
    ∀ i x y z, Levels.Row (V A) g i x y z ↔
      (mem i c ∧ Stage i x y z) ∨ (i = c ∧ x = a ∧ y = d ∧ z = t) := by
  intro i x y z
  rw [row,g₀]
  constructor
  · rintro (⟨j,b,v,w,m,s,k⟩|k)
    · obtain ⟨rfl,rfl,rfl,rfl⟩ :=
        (triple.mpr (rfl : record i x y z = _)).unique (triple.mpr k)
      exact .inl ⟨m,s⟩
    exact .inr ((triple.mpr (rfl : record i x y z = _)).unique (triple.mpr k))
  rintro (⟨m,s⟩|⟨rfl,rfl,rfl,rfl⟩)
  · exact .inl ⟨i,x,y,z,m,s,rfl⟩
  exact .inr rfl

theorem Stage.level (s : Stage i a d t) : Level i a :=
  ⟨fun n => s.limit n,fun _ h _ _ _ q => s.successor h q⟩

theorem run (ord : Head.Ord (V A) c)
    (prev : ∀ i, mem i c → ∃ a d t, Stage i a d t) :
    ∃ g a, Runs (V A) c g a := by
  obtain ⟨a,l⟩ := level ord prev
  obtain ⟨d,t,h⟩ := truth a
  obtain ⟨b,k⟩ := earlier ord
  obtain ⟨g,e⟩ := adjoin b (record c a d t)
  have g₀ (z) := (e z).trans (or_congr (k z) Iff.rfl)
  have j := current g₀
  have last : Levels.Row (V A) g c a d t :=
    (j _ _ _ _).mpr (.inr ⟨rfl,rfl,rfl,rfl⟩)
  have old {i x y z} (p : mem i c) :
      Levels.Row (V A) g i x y z ↔ Stage i x y z := by
    have ne : i ≠ c := by rintro rfl; exact irrefl _ p
    rw [j]
    simp [p,ne]
  refine ⟨g,a,ord,?_,?_,?_,d,t,last⟩
  · intro z m
    rcases (g₀ z).mp m with ⟨i,x,y,u,w,_,rfl⟩|rfl
    · exact ⟨_,_,_,_,.inl w,key _ _ _ _⟩
    exact ⟨_,_,_,_,.inr rfl,key _ _ _ _⟩
  · rintro i (m|rfl)
    · obtain ⟨x,y,z,v⟩ := prev _ m
      exact ⟨_,_,_,(old m).mpr v⟩
    exact ⟨_,_,_,last⟩
  intro i x y z p
  have data : Levels.Through (V A) c i ∧ Levels.Single (V A) g i x y z ∧
      RowTest (V A) x y z ∧ Level i x := by
    rcases (j _ _ _ _).mp p with ⟨w,s⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨.inl w,fun _ _ _ q => ((old w).mp q).unique s,s.truth,s.level⟩
    refine ⟨.inr rfl,?_,h,l⟩
    intro u v w r
    rcases (j _ _ _ _).mp r with ⟨n,_⟩|⟨_,q⟩
    · exact (irrefl _ n).elim
    exact q
  obtain ⟨th,sn,rt,lev⟩ := data
  refine ⟨th,sn,rt,?_,?_,?_⟩
  · intro vac z m
    obtain ⟨k,w,_⟩ := (lev.1 (fun ⟨_,o⟩ => vac _ o.1) z).mp m
    exact vac _ w
  · intro lim z
    refine (lev.1 lim.2 z).trans ⟨?_,?_⟩
    · rintro ⟨k,w,u,v,r,s,m⟩
      exact ⟨_,w,_,_,_,(old (th.down ord w)).mpr s,m⟩
    rintro ⟨k,w,u,v,r,s,m⟩
    exact ⟨_,w,_,_,_,(old (th.down ord w)).mp s,m⟩
  intro k v r s u t
  exact lev.2 _ v _ _ _ ((old (th.down ord v.1)).mp t)

/-- Every ordinal of the arithmetic background has a history through it,
including ordinals whose order is ill-founded in the metatheory. -/
theorem history : ∀ c : Obj A, Head.Ord (V A) c → ∃ g a, Runs (V A) c g a := by
  let P (c : Obj A) := Head.Ord (V A) c → ∃ g a, Runs (V A) c g a
  have p : Property P := by
    intro X Γ z l
    refine l.ordinal.imp (exObj ?_)
    intro Y Δ π m g k
    refine exObj ?_
    intro Z Θ ρ n a t
    exact run_def (l.comp (m.trans n)) (k.expr.comp n) t.expr
  refine Property.induct (P := P) p ?_
  intro c h ord
  refine run ord ?_
  intro i m
  obtain ⟨g,a,k⟩ := h _ m ((show Levels.Through (V A) c i from .inl m).ord ord)
  obtain ⟨d,t,q⟩ := k.2.2.2.2
  exact ⟨a,d,t,i,g,a,k,q⟩

theorem stage (ord : Head.Ord (V A) c) : ∃ a d t, Stage c a d t := by
  obtain ⟨g,a,h⟩ := history _ ord
  obtain ⟨d,t,k⟩ := h.2.2.2.2
  exact ⟨a,d,t,c,g,a,h,k⟩

#print axioms history
#print axioms stage

end Build

end OmegaY.PTO.Gap.SetTree
