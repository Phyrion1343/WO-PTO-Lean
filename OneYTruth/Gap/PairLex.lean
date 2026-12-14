import OneYTruth.Gap.SetRank
import OneYTruth.Gap.HeadBackground
import OneYTruth.Gap.TestGraphs

/-! Lexicographic collapse for internally given sets of pairs of ordinals.
The subset used to find a least first coordinate, and the fiber used
to find a least second coordinate, are internal sets. -/
namespace OmegaY.PTO.Gap.Thin.PairLex
open OneY.PairPTO.ACA.Second Formula Function Reduct
open Graph (Pair Entry)
variable {U : Type} {V : ℕ → U → U → Prop} {w r s x y t : U}

def Before (V : ℕ → U → U → Prop) (a b c d : U) :=
  Mem V a c ∨ (a = c ∧ Mem V b d)

def Lt (V : ℕ → U → U → Prop) (x y : U) :=
  ∃ a b c d, Pair V x a b ∧ Pair V y c d ∧ Before V a b c d

def order : BareRun.Binary where
  form _ x y :=
    let a := x+y+1
    let b := a+1
    let c := b+1
    let d := c+1
    .ex a (.ex b (.ex c (.ex d (.and (Graph.pair x a b)
      (.and (Graph.pair y c d) (alt (bel a c) (.and (.eq a c) (bel b d))))))))
  eval V _ x y := Lt V x y
  small _ _ _ := .exists' _ rfl (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
    (.both (Pure.pair_matrix _ _ _) (.both (Pure.pair_matrix _ _ _)
      (Val.alt_matrix (.mem _ _) (.both (.eq _ _) (.mem _ _))))))))
  slots w x y i h := by
    have := Pure.pair_slots x (x+y+1) (x+y+1+1) i
    have := Pure.pair_slots y (x+y+1+1+1) (x+y+1+1+1+1) i
    simp only [alt,bel,free,forall_const] at h
    grind only
  read w x y := by
    simp (disch := omega) only [Lt,Before,Graph.pair_real,Real,bel,Mem,real_alt,
      update_self,update_of_ne]

def Edges (V : ℕ → U → U → Prop) (w r : U) :=
  ∀ x y, Entry V r x y ↔ Mem V x w ∧ Mem V y w ∧ Lt V x y

def Pairs (V : ℕ → U → U → Prop) (w : U) :=
  ∀ z, Mem V z w → ∃ a b, Pair V z a b ∧ Head.Ord V a ∧ Head.Ord V b

theorem lt {a b c d : U} (p : Pair V x a b) (q : Pair V y c d) :
    Lt V x y ↔ Before V a b c d := by
  constructor
  · rintro ⟨i,j,k,l,h,g,bef⟩
    obtain ⟨rfl,rfl⟩ := h.injective p
    obtain ⟨rfl,rfl⟩ := g.injective q
    exact bef
  · exact fun e => ⟨_,_,_,_,p,q,e⟩

theorem trans (pw : Pairs V w) (hx : Mem V x w) (hy : Mem V y w)
    (ht : Mem V t w) (l : Lt V x y) (k : Lt V y t) : Lt V x t := by
  obtain ⟨a,b,p,_⟩ := pw _ hx
  obtain ⟨c,d,q,_⟩ := pw _ hy
  obtain ⟨e,f,g,h,i⟩ := pw _ ht
  rw [lt p q] at l
  rw [lt q g] at k
  rw [lt p g]
  rcases l with l|⟨rfl,l⟩ <;> rcases k with k|⟨rfl,k⟩
  · exact .inl (h.1 _ k _ l)
  · exact .inl l
  · exact .inl k
  · exact .inr ⟨rfl,i.1 _ k _ l⟩

variable (M : Head.Model V)
include M

theorem edges (w : U) : ∃ r, Edges V w r := TestGraphs.relation M order w

theorem unionSet (s : U) : ∃ u, ∀ z, Mem V z u ↔ ∃ i, Mem V i s ∧ Mem V z i := by
  have q := M.union (fun _ => s) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,Mem,
    update_self,update_of_ne] using q

theorem combine (s t : U) : ∃ w, ∀ z, Mem V z w ↔ Mem V z s ∨ Mem V z t := by
  obtain ⟨d,hd⟩ := Image.double M s t
  obtain ⟨w,hw⟩ := unionSet M d
  refine ⟨w,fun z => (hw z).trans ?_⟩
  constructor
  · rintro ⟨i,hi,h⟩
    rcases (hd _).mp hi with rfl|rfl
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨s,(hd _).mpr (.inl rfl),h⟩
    · exact ⟨t,(hd _).mpr (.inr rfl),h⟩

theorem projections (s : U) :
    (∃ t, ∀ a, Mem V a t ↔ ∃ b, Entry V s a b) ∧
    (∀ a, ∃ t, ∀ b, Mem V b t ↔ Entry V s a b) := by
  obtain ⟨p,hp⟩ := unionSet M s
  obtain ⟨q,hq⟩ := unionSet M p
  have bd {a b : U} (h : Entry V s a b) : Mem V a q ∧ Mem V b q := by
    obtain ⟨z,hz,i,d,_,g,u⟩ := h
    have hd := (hp _).mpr ⟨z,hz,(u d).mpr (.inr rfl)⟩
    exact ⟨(hq _).mpr ⟨d,hd,(g _).mpr (.inl rfl)⟩,
      (hq _).mpr ⟨d,hd,(g _).mpr (.inr rfl)⟩⟩
  constructor
  · have fresh : ¬(Formula.ex 6 (Graph.entry 5 0 6)).free false 2 := by
      intro h
      have := Pure.entry_slots 5 0 6 2 h.2
      omega
    obtain ⟨t,ht⟩ := M.separate _ (.exists' _ rfl (Pure.entry_matrix _ _ _)) fresh
      (update (fun _ => q) 5 s) (fun _ _ => False)
    simp (disch := decide) only [Real,Graph.entry_real,update_of_ne,update_self] at ht
    exact ⟨t,fun a => (ht a).trans (and_iff_right_of_imp fun ⟨_,h⟩ => (bd h).1)⟩
  · intro a
    have fresh : ¬(Graph.entry 5 6 0).free false 2 :=
      fun h => by have := Pure.entry_slots _ _ _ _ h; omega
    obtain ⟨t,ht⟩ := M.separate _ (Pure.entry_matrix _ _ _) fresh
      (update (update (fun _ => q) 5 s) 6 a) (fun _ _ => False)
    simp (disch := decide) only [Graph.entry_real,update_of_ne,update_self] at ht
    exact ⟨t,fun b => (ht b).trans (and_iff_right_of_imp fun h => (bd h).2)⟩

theorem minima (pw : Pairs V w) (e : Edges V w r) : SetRank.Min V w r := by
  rintro s sub ⟨z,hz⟩
  obtain ⟨i,j,p,_⟩ := pw z (sub z hz)
  obtain ⟨⟨a,ha⟩,f⟩ := projections M s
  obtain ⟨u,hu,first⟩ := (HeadBackground.head M).regular a
    ⟨i,(ha i).mpr ⟨j,z,hz,p⟩⟩
  obtain ⟨b,hb⟩ := f u
  obtain ⟨l,q⟩ := (ha _).mp hu
  obtain ⟨v,hv,second⟩ := (HeadBackground.head M).regular b ⟨l,(hb _).mpr q⟩
  obtain ⟨x,hx,m⟩ := (hb _).mp hv
  refine ⟨x,hx,?_⟩
  intro y hy edge
  obtain ⟨c,d,n,_⟩ := pw y (sub _ hy)
  rcases (lt n m).mp ((e _ _).mp edge).2.2 with h|⟨rfl,h⟩
  · exact first _ h ((ha _).mpr ⟨_,y,hy,n⟩)
  · exact second _ h ((hb _).mpr ⟨y,hy,n⟩)

#print axioms minima
end OmegaY.PTO.Gap.Thin.PairLex
