import OneYTruth.Gap.PairLex

/-! Lexicographic sums and products will be computed on different
sets for different arguments. Initiality identifies the ranks on their
overlap, with no appeal to external induction along the head. -/
namespace OmegaY.PTO.Gap.Thin.PairLex
open OneY.PairPTO.ACA.Second Formula Function Reduct
open Graph (Pair Entry)
open SetRank (Value)
variable {U : Type} {V : ℕ → U → U → Prop} {w r w' r' x y z : U}

structure Initial (V : ℕ → U → U → Prop) (w w' : U) : Prop where
  sub : ∀ x, Mem V x w → Mem V x w'
  down : ∀ x, Mem V x w → ∀ y, Mem V y w' → Lt V y x → Mem V y w

theorem Initial.transfer (inc : Initial V w w') (e : Edges V w r) (e' : Edges V w' r')
    (h : Value V w r x y) : Value V w' r' x y := by
  obtain ⟨f,h,a⟩ := h
  refine ⟨f,?_,a⟩
  intro i v b
  obtain ⟨mi,t,g⟩ := h _ _ b
  have equiv (j : U) : (Mem V j w' ∧ Entry V r' j i) ↔ (Mem V j w ∧ Entry V r j i) := by
    rw [e,e']
    constructor
    · rintro ⟨mj,_,_,l⟩
      have k := inc.down _ mi _ mj l
      exact ⟨k,k,mi,l⟩
    · rintro ⟨mj,_,_,l⟩
      exact ⟨inc.sub _ mj,inc.sub _ mj,inc.sub _ mi,l⟩
  refine ⟨inc.sub _ mi,fun j mj c => ?_,fun u => ?_⟩
  · exact t _ ((equiv j).mp ⟨mj,c⟩).1 ((equiv j).mp ⟨mj,c⟩).2
  · rw [g]
    exact exists_congr fun j => by rw [← and_assoc,← and_assoc,equiv]

structure Segment (V : ℕ → U → U → Prop) (w w' x : U) : Prop where
  top : Mem V x w'
  pred : ∀ y, Mem V y w ↔ Mem V y w' ∧ Lt V y x

theorem Segment.initial (s : Segment V w w' x) (p : Pairs V w') : Initial V w w' where
  sub _ m := ((s.pred _).mp m).1
  down _ m _ h l :=
    let k := (s.pred _).mp m
    (s.pred _).mpr ⟨h,trans p h k.1 s.top l k.2⟩

theorem Segment.inherit (s : Segment V w w' x) (p : Pairs V w') : Pairs V w :=
  fun _ h => p _ ((s.pred _).mp h).1

variable (M : Head.Model V)
include M

theorem predecessors (p : Pairs V w) (e : Edges V w r) (v : Value V w r x y) (u : U) :
    Mem V u y ↔ ∃ j, Lt V j x ∧ Value V w r j u := by
  rw [SetRank.Value.predecessors M (minima M p e) v]
  exact exists_congr fun j => ⟨fun ⟨_,b,t⟩ => ⟨((e _ _).mp b).2.2,t⟩,
    fun ⟨l,t⟩ => ⟨t.mem,(e _ _).mpr ⟨t.mem,v.mem,l⟩,t⟩⟩

theorem transitive (p : Pairs V w) (e : Edges V w r) (v : Value V w r x y) :
    Head.Trans V y := by
  intro u hu t ht
  obtain ⟨i,l,k⟩ := (predecessors M p e v u).mp hu
  obtain ⟨j,h,a⟩ := (predecessors M p e k t).mp ht
  exact (predecessors M p e v t).mpr ⟨j,trans p a.mem k.mem v.mem h l,a⟩

theorem ordinal (p : Pairs V w) (e : Edges V w r) (v : Value V w r x y) : Head.Ord V y := by
  refine ⟨transitive M p e v,fun u hu => ?_⟩
  obtain ⟨i,_,k⟩ := (predecessors M p e v u).mp hu
  exact transitive M p e k

theorem height (p : Pairs V w) (e : Edges V w r) :
    ∃ a, ∀ z, Mem V z a ↔ ∃ x, Value V w r x z := by
  have m := minima M p e
  have ax := M.replace _ (SetRank.value_matrix 1)
    (SetRank.value_fresh _ _ (by decide) (by decide) (by decide))
    (SetRank.value_fresh _ _ (by decide) (by decide) (by decide))
    (SetRank.marked w r) (fun _ _ => False)
  simp (disch := decide) only [SetRank.marked,SetRank.value_real,update_self,update_of_ne] at ax
  obtain ⟨a,ha⟩ := ax (fun x h => by
    obtain ⟨y,t⟩ := SetRank.total M m h
    exact ⟨y,fun z => ⟨fun l => SetRank.unique M m l t,fun l => l.symm ▸ t⟩⟩)
  exact ⟨a,fun z => (ha z).trans (exists_congr fun _ =>
    and_iff_right_of_imp fun t => t.mem)⟩

def Size (V : ℕ → U → U → Prop) (w y : U) :=
  ∃ r, Edges V w r ∧ ∀ z, Mem V z y ↔ ∃ x, Value V w r x z

theorem size (p : Pairs V w) : ∃ y, Size V w y := by
  obtain ⟨r,e⟩ := edges M w
  obtain ⟨y,h⟩ := height M p e
  exact ⟨y,r,e,h⟩

theorem Size.ord (p : Pairs V w) (h : Size V w y) : Head.Ord V y := by
  obtain ⟨r,e,t⟩ := h
  constructor
  · intro u l v m
    obtain ⟨x,hx⟩ := (t u).mp l
    obtain ⟨j,_,v⟩ := (predecessors M p e hx _).mp m
    exact (t _).mpr ⟨j,v⟩
  · intro u m
    obtain ⟨x,hx⟩ := (t u).mp m
    exact transitive M p e hx

theorem Segment.value (s : Segment V w w' x) (p : Pairs V w') (e : Edges V w' r')
    (h : Size V w y) : Value V w' r' x y := by
  obtain ⟨r,f,g⟩ := h
  have m := minima M p e
  obtain ⟨u,v⟩ := SetRank.total M m s.top
  suffices y = u by exact this.symm ▸ v
  apply Image.ext M
  intro z
  rw [g,predecessors M p e v]
  apply exists_congr
  intro j
  constructor
  · intro k
    exact ⟨((s.pred _).mp k.mem).2,(s.initial p).transfer f e k⟩
  · rintro ⟨l,k⟩
    obtain ⟨b,a⟩ := SetRank.total M (minima M (s.inherit p) f) ((s.pred _).mpr ⟨k.mem,l⟩)
    exact SetRank.unique M m ((s.initial p).transfer f e a) k ▸ a

theorem Segment.less (s : Segment V w w' x) (p : Pairs V w') (h : Size V w y)
    (h' : Size V w' z) : Mem V y z := by
  obtain ⟨r,e,t⟩ := h'
  exact (t y).mpr ⟨x,s.value M p e h⟩

#print axioms size
#print axioms Segment.less
end OmegaY.PTO.Gap.Thin.PairLex
