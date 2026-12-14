import OneYTruth.Gap.HistoryUnique

/-!
# Truncation and assembly of histories

A cut of an existing graph can be formed by bounded separation.
Conversely, to extend a compatible union it suffices to provide the
new level, its valuation domain and its truth table and to check just
that row against the strict past. We do not add any field to old rows.
-/
namespace OmegaY.PTO.Gap.Thin.Levels
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {η θ g k a b v w t s i j z u : U}

namespace History

/-- Earlier and current rows agree. The later rows need not exist
on either side. -/
theorem check_move {L : Local U} (h : CheckRow V L η g i a v t)
    (m : Through V θ i) (e : ∀ j, Through V i j → Same V g k j) :
    CheckRow V L θ k i a v t := by
  obtain ⟨_,one,r,l,lim,succ⟩ := h
  refine ⟨m,fun x d p q => one _ _ _ ((e _ (.inr rfl) _ _ _).mpr q),r,l,?_,?_⟩
  · intro c x
    rw [lim c x]
    constructor
    · rintro ⟨j,h,b,w,s,t,m⟩
      exact ⟨j,h,b,w,s,(e _ (.inl h) _ _ _).mp t,m⟩
    rintro ⟨j,h,b,w,s,t,m⟩
    exact ⟨j,h,b,w,s,(e _ (.inl h) _ _ _).mpr t,m⟩
  exact fun j p x d f q => succ _ p _ _ _ ((e _ (.inl p.1) _ _ _).mpr q)

def Slice (V : ℕ → U → U → Prop) (g i k : U) :=
  ∀ z, Mem V z k ↔ Mem V z g ∧ ∃ j, Through V i j ∧ Points V z j

theorem slice_exists (H : HeadData V) (g i : U) : ∃ k, Slice V g i k := by
  let f := Val.Bounded.every 9 0 (bel 8 9)
  let p := alt (bounded 8 10 f) (Val.Bounded.every 9 0 (bel 10 9))
  have small : Matrix true p := Val.Bounded.alt_small
    (.bd _ _ (by decide) (Val.Bounded.every_small (by decide) (.mem _ _)))
    (Val.Bounded.every_small (by decide) (.mem _ _))
  have fresh : ¬p.free false 2 := by simp [p,f,alt,bounded,Val.Bounded.every,bel,free]
  let σ : ℕ → U := update (fun _ => g) 10 i
  obtain ⟨z,h⟩ := separate H p small fresh σ
  simp (disch := decide) only [p,f,real_alt,bounded,Val.Bounded.every_real,
    Real,bel,Mem,σ,update_self,update_of_ne] at h
  refine ⟨z,fun x => (h _).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro (⟨y,l,r⟩|l)
    · exact ⟨y,.inl l,r⟩
    exact ⟨i,.inr rfl,l⟩
  rintro ⟨y,m|rfl,r⟩
  · exact .inl ⟨y,m,r⟩
  exact .inr r

theorem Slice.same (h : Slice V g i k) (m : Through V i j) : Same V g k j := by
  intro x d f
  constructor
  · rintro ⟨y,a,p⟩
    exact ⟨y,(h _).mpr ⟨a,j,m,p.points⟩,p⟩
  rintro ⟨y,a,p⟩
  exact ⟨y,((h _).mp a).1,p⟩

theorem Slice.run {L : Local U} (h : Slice V g i k) (l : History V L η g z)
    (r : Row V g i a v t) : History V L i k a := by
  have m := (l.2.2.2.1 _ _ _ _ r).1
  have o := m.ord l.1
  refine ⟨o,?_,?_,?_,v,t,(h.same (.inr rfl) _ _ _).mp r⟩
  · intro y c
    obtain ⟨b,j,e,p⟩ := (h _).mp c
    obtain ⟨j',x,d,f,_,q⟩ := l.2.1 _ b
    obtain rfl := q.key p
    exact ⟨j,x,d,f,e,q⟩
  · intro j y
    obtain ⟨x,d,f,q⟩ := l.2.2.1 _ (m.trans l.1 y)
    exact ⟨x,d,f,(h.same y _ _ _).mp q⟩
  intro j x d f q
  obtain ⟨y,s,p⟩ := q
  obtain ⟨b,j',e,u⟩ := (h _).mp s
  obtain rfl := p.key u
  exact check_move (l.2.2.2.1 _ _ _ _ ⟨y,b,p⟩) e (fun _ j => h.same (e.trans o j))

theorem restrict (H : HeadData V) {L : Local U} (l : History V L η g z)
    (r : Row V g i a v t) : ∃ k, Slice V g i k ∧ History V L i k a := by
  obtain ⟨k,h⟩ := slice_exists H g i
  exact ⟨k,h,h.run l r⟩

def Pool (V : ℕ → U → U → Prop) (p i g : U) :=
  ∀ y, Mem V y g ↔ ∃ j h x, Mem V j i ∧ Mem V h p ∧ Runs V j h x ∧ Mem V y h

def Supply (V : ℕ → U → U → Prop) (p i : U) :=
  ∀ j, Mem V j i → ∃ h x, Mem V h p ∧ Runs V j h x

/-- When the scanned graph contains a row it came from a certified
history ending strictly before the new cutoff. -/
theorem Pool.clean {p : U} (o : Head.Ord V i) (h : Pool V p i g) (m : Mem V z g) :
    ∃ j a v t, Mem V j i ∧ Triple V z j a v t := by
  obtain ⟨j,k,x,n,_,r,f⟩ := (h _).mp m
  obtain ⟨l,b,d,t,e,q⟩ := r.2.1 _ f
  exact ⟨l,b,d,t,e.elim (o.1 _ n _) (fun t => t.symm ▸ n),q⟩


def Past (V : ℕ → U → U → Prop) (i g : U) :=
  (∀ z, Mem V z g → ∃ j a v t, Mem V j i ∧ Triple V z j a v t) ∧
  (∀ j, Mem V j i → ∃ a v t, Row V g j a v t) ∧
  Rows V (Truth.tests V) i g

/-- Every certified history encountered in a scan is preserved verbatim. -/
theorem Pool.same (H : HeadData V) {p : U} (h : Pool V p i g)
    (m : Mem V j i) (l : Mem V k p) (r : Runs V j k a) (e : Through V j z) :
    Same V k g z := by
  intro x d f
  constructor
  · rintro ⟨y,u,q⟩
    exact ⟨y,(h _).mpr ⟨j,k,a,m,l,r,u⟩,q⟩
  rintro ⟨y,u,q⟩
  obtain ⟨j',k',a',_,_,r',b⟩ := (h _).mp u
  have t : Row V k' z x d f := ⟨y,b,q⟩
  exact (coherent H r' r (r'.2.2.2.1 _ _ _ _ t).1 e _ _ _).mp t

theorem Pool.past (H : HeadData V) {p : U} (o : Head.Ord V i)
    (h : Pool V p i g) (supply : Supply V p i) : Past V i g := by
  refine ⟨fun _ => h.clean o,?_,?_⟩
  · intro j m
    obtain ⟨k,x,l,r⟩ := supply _ m
    obtain ⟨v,t,q⟩ := r.2.2.2.2
    exact ⟨x,v,t,(h.same H m l r (.inr rfl) _ _ _).mp q⟩
  rintro j x d f ⟨y,m,q⟩
  obtain ⟨j',k,a,n,l,r,b⟩ := (h _).mp m
  have t := r.2.2.2.1 _ _ _ _ ⟨y,b,q⟩
  exact check_move t (Through.trans o (.inl n) t.1)
    (fun _ e => h.same H n l r (t.1.trans r.1 e))

theorem Past.below (h : Past V i g) (r : Row V g j a v t) : Mem V j i := by
  obtain ⟨z,m,q⟩ := r
  obtain ⟨j',_,_,_,n,p⟩ := h.1 _ m
  exact (q.unique p).1.symm ▸ n

def Fresh (V : ℕ → U → U → Prop) (i g a v t : U) :=
  Truth.RowTest V a v t ∧ (Vacant V i → Vacant V a) ∧ Limit V g i a ∧
    Successor V (Truth.tests V) g i a

def Add (V : ℕ → U → U → Prop) (g k z : U) :=
  ∀ x, Mem V x k ↔ Mem V x g ∨ x = z

theorem Add.rows (m : Add V g k z) (q : Triple V z i a v t) :
    Row V k j b w s ↔ Row V g j b w s ∨ (j = i ∧ b = a ∧ w = v ∧ s = t) := by
  constructor
  · rintro ⟨y,h,p⟩
    rcases (m _).mp h with h|rfl
    · exact .inl ⟨y,h,p⟩
    exact .inr (p.unique q)
  rintro (⟨y,h,p⟩|⟨rfl,rfl,rfl,rfl⟩)
  · exact ⟨y,(m _).mpr (.inl h),p⟩
  exact ⟨_,(m _).mpr (.inr rfl),q⟩

theorem Add.same (H : HeadData V) (m : Add V g k z)
    (q : Triple V z i a v t) (n : Mem V j i) : Same V g k j := by
  intro b w s
  rw [m.rows q]
  symm
  exact or_iff_left (fun h => irreflexive H i (h.1 ▸ n))

theorem Past.append (H : HeadData V) (o : Head.Ord V i) (h : Past V i g)
    (f : Fresh V i g a v t) (m : Add V g k z) (q : Triple V z i a v t) :
    Runs V i k a := by
  have top : Row V k i a v t := (m.rows q).mpr (.inr ⟨rfl,rfl,rfl,rfl⟩)
  refine ⟨o,?_,?_,?_,v,t,top⟩
  · intro x p
    rcases (m _).mp p with p|rfl
    · obtain ⟨j,b,w,s,n,e⟩ := h.1 _ p
      exact ⟨j,b,w,s,.inl n,e⟩
    exact ⟨i,a,v,t,.inr rfl,q⟩
  · rintro j (n|rfl)
    · obtain ⟨b,w,s,p⟩ := h.2.1 _ n
      exact ⟨b,w,s,(m.rows q).mpr (.inl p)⟩
    exact ⟨_,_,_,top⟩
  intro j b w s r
  rcases (m.rows q).mp r with r|⟨rfl,rfl,rfl,rfl⟩
  · have n := h.below r
    exact check_move (h.2.2 _ _ _ _ r) (.inl n)
      (fun _ e => m.same H q (e.elim (o.1 _ n _) (fun t => t.symm ▸ n)))
  refine ⟨.inr rfl,?_,f.1,f.2.1,?_,?_⟩
  · intro x d p r'
    rcases (m.rows q).mp r' with r'|r'
    · exact (irreflexive H _ (h.below r')).elim
    exact r'.2
  · intro c x
    rw [f.2.2.1 c x]
    constructor
    · rintro ⟨l,n,b,w,s,e,y⟩
      exact ⟨l,n,b,w,s,(m.same H q n _ _ _).mp e,y⟩
    rintro ⟨l,n,b,w,s,e,y⟩
    exact ⟨l,n,b,w,s,(m.same H q n _ _ _).mpr e,y⟩
  exact fun _ p _ _ _ e => f.2.2.2 _ p _ _ _ ((m.same H q p.1 _ _ _).mpr e)


theorem double_exists (H : HeadData V) (x y : U) : ∃ z, Graph.Double V z x y := by
  have q := H.base _ .pair (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,Mem,Graph.Double,
    update_self,update_of_ne] using q

theorem pair_exists (H : HeadData V) (x y : U) : ∃ z, Graph.Pair V z x y := by
  obtain ⟨s,h⟩ := double_exists H x x
  obtain ⟨d,k⟩ := double_exists H x y
  obtain ⟨z,b⟩ := double_exists H s d
  exact ⟨z,s,d,h,k,b⟩

theorem triple_exists (H : HeadData V) (i a v t : U) : ∃ z, Triple V z i a v t := by
  obtain ⟨n,x⟩ := pair_exists H v t
  obtain ⟨m,y⟩ := pair_exists H a n
  obtain ⟨z,h⟩ := pair_exists H i m
  exact ⟨z,m,n,h,y,x⟩

theorem add_exists (H : HeadData V) (g z : U) : ∃ k, Add V g k z := by
  obtain ⟨s,h⟩ := double_exists H z z
  obtain ⟨k,l⟩ := Parse.Descent.join_obj (H.base _ .union) (H.base _ .pair) g s
  exact ⟨k,fun x => (l x).trans (or_congr Iff.rfl ((h x).trans (by simp)))⟩

theorem Past.finish (H : HeadData V) (o : Head.Ord V i) (h : Past V i g)
    (f : Fresh V i g a v t) : ∃ k, Runs V i k a := by
  obtain ⟨z,q⟩ := triple_exists H i a v t
  obtain ⟨k,m⟩ := add_exists H g z
  exact ⟨k,h.append H o f m q⟩

#print axioms restrict
#print axioms Pool.past
#print axioms Past.finish
end History
end OmegaY.PTO.Gap.Thin.Levels
