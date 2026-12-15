import OneYTruth.Gap.HistorySlice

/-! # Open histories with a set at the cut
The graph stops *before* the last level. In particular a witness contains
neither a valuation set nor a satisfaction relation at the last level.
All quantifiers in the construction range over the ambient structure. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO.ACA.Second Reduct Formula Function Levels
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {σ : ℕ → U} {ζ : ℕ → U → Prop} {c g z i a v t k : U}

def Strict (V : ℕ → U → U → Prop) (c g z : U) :=
  Head.Ord V c ∧
  (∀ u, Mem V u g → ∃ i a v t, Mem V i c ∧ Triple V u i a v t) ∧
  (∀ i, Mem V i c → ∃ a v t, Levels.Row V g i a v t) ∧
  Rows V (Truth.tests V) c g ∧
  (∀ x, Mem V x z ↔ ∃ i a v t, Levels.Row V g i a v t ∧ Mem V x a)

def strictClean : Formula :=
  .all 16 (.imp (bel 16 1) (.ex 3 (.ex 4 (.ex 5 (.ex 6
    (.and (bel 3 0) (triple 16 3 4 5 6)))))))
def strictTotal : Formula :=
  .all 3 (.imp (bel 3 0) (.ex 4 (.ex 5 (.ex 6 (atRow 3 4 5 6)))))
def joined : Formula :=
  .all 11 (iffF (bel 11 2) (.ex 3 (.ex 4 (.ex 5 (.ex 6
    (.and (atRow 3 4 5 6) (bel 11 4)))))))
def strict : Formula :=
  .and (ordSet 0) (.and strictClean (.and strictTotal (.and (rows Truth.checks) joined)))

theorem strict_first : strict.firstOrder := by
  have r : (rows Truth.checks).firstOrder := (history_first Truth.checks).2.2.2.1
  simp [strict,strictClean,strictTotal,joined,ordSet,transSet,Formula.all,Formula.imp,
    iffF,bel,firstOrder,atRow_first,triple_first,r]

theorem strict_real : strict.Real V D σ ζ ↔ Strict V (σ 0) (σ 1) (σ 2) := by
  simp (disch := decide) only [strict,Strict,Real,Head.ord_real,strictClean,strictTotal,joined,
    real_all,real_imp,real_iffF,triple_real,atRow_real,(Truth.checked V).rows_real,bel,Mem,
    update_self,update_of_ne]

theorem Strict.pre (s : Strict V c g z) (r : Levels.Row V g i a v t) : Mem V i c := by
  obtain ⟨u,m,f⟩ := r
  obtain ⟨j,b,w,y,h,p⟩ := s.2.1 _ m
  exact (f.unique p).1.symm ▸ h

theorem Strict.subset (s : Strict V c g z) (r : Levels.Row V g i a v t)
    (x : U) (m : Mem V x a) : Mem V x z :=
  (s.2.2.2.2 x).mpr ⟨i,a,v,t,r,m⟩

theorem Strict.cut (H : HeadData V) (s : Strict V c g z) (hi : Mem V i c) :
    ∃ k a, History.Slice V g i k ∧ History.Runs V i k a ∧
      (∀ x, Mem V x a → Mem V x z) := by
  obtain ⟨a,v,t,r⟩ := s.2.2.1 _ hi
  obtain ⟨k,h⟩ := History.slice_exists H g i
  have m : Through V c i := .inl hi
  have o := m.ord s.1
  refine ⟨k,a,h,⟨o,?_,?_,?_,v,t,(h.same (.inr rfl) _ _ _).mp r⟩,s.subset r⟩
  · intro y f
    obtain ⟨b,j,e,p⟩ := (h _).mp f
    obtain ⟨j',x,d,u,_,q⟩ := s.2.1 _ b
    obtain rfl := q.key p
    exact ⟨j,x,d,u,e,q⟩
  · intro j e
    have l : Mem V j c := by
      rcases e with f|rfl
      · exact m.down s.1 f
      exact hi
    obtain ⟨x,d,u,q⟩ := s.2.2.1 _ l
    exact ⟨x,d,u,(h.same e _ _ _).mp q⟩
  rintro j x d f ⟨y,u,p⟩
  obtain ⟨b,j',e,w⟩ := (h _).mp u
  obtain rfl := p.key w
  exact History.check_move (s.2.2.2.1 _ _ _ _ ⟨y,b,p⟩) e (fun _ j => h.same (e.trans o j))

theorem Strict.coherent (H : HeadData V) (s : Strict V c g z) (e : Mem V i c)
    {d : U} (h : History.Runs V i k d) (p : Through V i a) : History.Same V g k a := by
  obtain ⟨l,b,sl,r,_⟩ := s.cut H e
  exact fun _ _ _ => (sl.same p _ _ _).trans (History.coherent H r h p p _ _ _)

theorem Strict.unique (H : HeadData V) (s : Strict V c g z)
    {d : U} (q : Strict V c k d) : g = k ∧ z = d := by
  have side : ∀ {g z k d : U}, Strict V c g z → Strict V c k d →
      ∀ y, Mem V y g → Mem V y k := by
    intro g z k d l r y m
    obtain ⟨i,a,v,t,e,h⟩ := l.2.1 _ m
    obtain ⟨j,b,sl,p,_⟩ := l.cut H e
    obtain ⟨j',b',sl',p',_⟩ := r.cut H e
    obtain ⟨rfl,_⟩ := History.unique H p p'
    exact ((sl' y).mp ((sl y).mpr ⟨m,i,.inr rfl,h.points⟩)).1
  obtain rfl := Check.ext H g k fun x => ⟨side s q x,side q s x⟩
  exact ⟨rfl,Check.ext H z d fun x => (s.2.2.2.2 x).trans (q.2.2.2.2 x).symm⟩

end OmegaY.PTO.Gap.Thin.Bare
