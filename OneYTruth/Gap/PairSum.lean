import OneYTruth.Gap.PairInitial
import OneYTruth.Gap.Uniform

/-! Addition by an internal disjoint sum. On the first summand the
inverse of the tagging operation is already a partial collapse. -/
namespace OmegaY.PTO.Gap.Thin.PairLex
open OneY.PairPTO.ACA.Second Formula Function Reduct
open Graph (Pair Entry)
open SetRank (Value)
variable {U : Type} {V : ℕ → U → U → Prop} {a b w r l h x y w' b' : U}

theorem member_ord (o : Head.Ord V a) (m : Mem V x a) : Head.Ord V x :=
  ⟨o.2 _ m,fun _ n => o.2 _ (o.1 _ m _ n)⟩

structure SumDomain (V : ℕ → U → U → Prop) (l h a b w : U) : Prop where
  left : Head.Ord V l
  right : Head.Ord V h
  lt : Mem V l h
  ne : l ≠ h
  lo : Head.Ord V a
  hi : Head.Ord V b
  spec : ∀ z, Mem V z w ↔ (∃ i, Mem V i a ∧ Pair V z l i) ∨ (∃ j, Mem V j b ∧ Pair V z h j)

variable (M : Head.Model V)
include M

theorem irr (x : U) : ¬Mem V x x := by
  obtain ⟨d,t⟩ := Image.double M x x
  obtain ⟨y,hy,e⟩ := (HeadBackground.head M).regular _ ⟨x,(t x).mpr (.inl rfl)⟩
  obtain rfl := ((t y).mp hy).elim id id
  exact fun m => e _ m hy

theorem sumDomain (lo : Head.Ord V l) (hi : Head.Ord V h) (lt : Mem V l h)
    (oa : Head.Ord V a) (ob : Head.Ord V b) : ∃ w, SumDomain V l h a b w := by
  obtain ⟨s,hs⟩ := TestGraphs.fiber M l a
  obtain ⟨t,ht⟩ := TestGraphs.fiber M h b
  obtain ⟨w,hw⟩ := combine M s t
  exact ⟨w,lo,hi,lt,fun e => irr M h (e ▸ lt),oa,ob,
    fun z => (hw z).trans (or_congr (hs z) (ht z))⟩

namespace SumDomain
variable (d : SumDomain V l h a b w)
include d

omit M in
theorem pairs : Pairs V w := by
  intro z hz
  rcases (d.spec z).mp hz with ⟨i,mi,p⟩|⟨j,mj,p⟩
  · exact ⟨_,_,p,d.left,member_ord d.lo mi⟩
  · exact ⟨_,_,p,d.right,member_ord d.hi mj⟩

theorem segment (q : SumDomain V l h a b' w') (mb : Mem V b b') :
    ∃ z, Segment V w w' z := by
  obtain ⟨z,p⟩ := Image.pair M h b
  refine ⟨z,(q.spec _).mpr (.inr ⟨_,mb,p⟩),fun y => ?_⟩
  rw [d.spec,q.spec]
  constructor
  · rintro (⟨i,m,t⟩|⟨j,m,t⟩)
    · exact ⟨.inl ⟨_,m,t⟩,(PairLex.lt t p).mpr (.inl d.lt)⟩
    · exact ⟨.inr ⟨_,q.hi.1 _ mb _ m,t⟩,(PairLex.lt t p).mpr (.inr ⟨rfl,m⟩)⟩
  · rintro ⟨u,v⟩
    rcases u with s|⟨j,_,t⟩
    · exact .inl s
    · exact .inr ⟨j,((PairLex.lt t p).mp v |>.resolve_left (irr M _)).2,t⟩

/-- Project (l,i) to i by two replacements, then use it as a
partial solution in the disjoint sum. -/
theorem first (e : Edges V w r) {z i : U} (p : Pair V z l i) (m : Mem V i a) :
    Value V w r z i := by
  obtain ⟨s,hs⟩ := TestGraphs.fiber M l a
  have fresh (j : ℕ) (f : (Graph.pair 0 6 5).free false j) :
      j = 0 ∨ j = 5 ∨ 6 ≤ j := by have := Pure.pair_slots _ _ _ _ f; omega
  obtain ⟨g,_,hg⟩ := Image.graph M _ (Pure.pair_matrix _ _ _) fresh (fun _ => l) s
    (fun x y => Pair V x l y) (by
      intro x y
      simp (disch := decide) only [Graph.pair_real,update_self,update_of_ne]) (fun x hx => by
        obtain ⟨u,_,q⟩ := (hs x).mp hx
        exact ⟨u,fun y => ⟨fun t => (t.injective q).2,fun t => t.symm ▸ q⟩⟩)
  refine ⟨g,?_,(hg z i).mpr ⟨(hs _).mpr ⟨i,m,p⟩,p⟩⟩
  intro x y bxy
  obtain ⟨mx,q⟩ := (hg _ _).mp bxy
  obtain ⟨j,mj,u⟩ := (hs x).mp mx
  obtain rfl := (u.injective q).2
  have wx := (d.spec x).mpr (.inl ⟨_,mj,q⟩)
  have earlier (t : U) (mt : Mem V t w) (l' : Entry V r t x) :
      ∃ v, Mem V v j ∧ Pair V t l v := by
    have rtx := ((e t x).mp l').2.2
    rcases (d.spec t).mp mt with ⟨v,_,n⟩|⟨v,_,n⟩
    · exact ⟨_,((PairLex.lt n q).mp rtx |>.resolve_left (irr M _)).2,n⟩
    · rcases (PairLex.lt n q).mp rtx with m|⟨eq,_⟩
      · exact (irr M h (d.right.1 _ d.lt _ m)).elim
      · exact (d.ne eq.symm).elim
  refine ⟨wx,fun t mt l' => ?_,fun v => ?_⟩
  · obtain ⟨v,mv,n⟩ := earlier t mt l'
    exact ⟨v,(hg _ _).mpr ⟨(hs _).mpr ⟨v,d.lo.1 _ mj _ mv,n⟩,n⟩⟩
  · constructor
    · intro mv
      obtain ⟨t,n⟩ := Image.pair M l v
      have st := (hs _).mpr ⟨_,d.lo.1 _ mj _ mv,n⟩
      have wt := (d.spec t).mpr (.inl ((hs t).mp st))
      exact ⟨t,wt,(e _ _).mpr ⟨wt,wx,(PairLex.lt n q).mpr (.inr ⟨rfl,mv⟩)⟩,
        (hg _ _).mpr ⟨st,n⟩⟩
    · rintro ⟨t,mt,rt,et⟩
      obtain ⟨v',mv',n⟩ := earlier t mt rt
      exact (n.injective ((hg _ _).mp et).2).2 ▸ mv'

theorem grows (sz : Size V w y) : ¬Mem V y a := by
  intro m
  obtain ⟨r,e,hg⟩ := sz
  obtain ⟨z,p⟩ := Image.pair M l y
  exact irr M y ((hg _).mpr ⟨z,d.first M e p m⟩)

end SumDomain
#print axioms SumDomain.grows
#print axioms SumDomain.segment
end OmegaY.PTO.Gap.Thin.PairLex
