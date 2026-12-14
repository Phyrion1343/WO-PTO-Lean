import OneYTruth.Gap.NamePlot

/-! # From a collapse of ordinal pairs to the literal comparison chart -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}


theorem zero_ord (e : Thin.Index.Zero V x) : Head.Ord V x :=
  ⟨fun t m => (e t m).elim,fun t m => (e t m).elim⟩

theorem one_ord (e : Thin.Index.One V x) : Head.Ord V x := by
  obtain ⟨u,t,l⟩ := e
  exact Canonical.ord_succ (zero_ord t) fun z => (l _).trans (by simp [t z])

theorem point_ord (oa : Head.Ord V a) (ob : Head.Ord V b)
    (e : Thin.Index.Point V mul a b i j) : Head.Ord V i ∧ Head.Ord V j := by
  cases mul
  · rcases e with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨zero_ord p,PairLex.member_ord oa q⟩
    exact ⟨one_ord p,PairLex.member_ord ob q⟩
  exact ⟨PairLex.member_ord ob e.1,PairLex.member_ord oa e.2⟩

theorem point_small (H : HeadData V) : Small₂ V (Thin.Index.Point V mul a b) := by
  intro X Γ f g p q
  cases mul
  · obtain ⟨z,_,e⟩ := PacketTower.zero H
    obtain ⟨s,m⟩ := PacketTower.one H
    have i := (Def.eq (V := V) p (Term.const z)).congr (Q := fun x => Thin.Index.Zero V (f x))
      (fun _ => ⟨fun t => t.symm ▸ e,fun t => PacketTower.zero_eq H t e⟩)
    have j := (Def.eq (V := V) p (Term.const s)).congr (Q := fun x => Thin.Index.One V (f x))
      (fun _ => ⟨fun t => t.symm ▸ m,fun t => PacketTower.one_eq H t m⟩)
    exact (i.and (Def.mem q (.const _))).or (j.and (Def.mem q (.const _)))
  exact (Def.mem p (.const _)).and (Def.mem q (.const _))

theorem point_bounds (H : HeadData V) (mul : Bool) (a b : U) :
    ∃ s t, ∀ i j, Thin.Index.Point V mul a b i j → Mem V i s ∧ Mem V j t := by
  cases mul
  · obtain ⟨z,_,e⟩ := PacketTower.zero H
    obtain ⟨s,m⟩ := PacketTower.one H
    obtain ⟨c,u⟩ := double_exists H z s
    obtain ⟨w,f⟩ := union H a b
    refine ⟨c,w,?_⟩
    rintro i j (⟨l,t⟩|⟨l,t⟩)
    · exact ⟨(u _).mpr (.inl (PacketTower.zero_eq H l e)),(f _).mpr (.inl t)⟩
    exact ⟨(u _).mpr (.inr (PacketTower.one_eq H l m)),(f _).mpr (.inr t)⟩
  exact ⟨b,a,fun _ _ h => h⟩

theorem point_pairs (oa : Head.Ord V a) (ob : Head.Ord V b)
    (e : Draws V w (Thin.Index.Point V mul a b)) : PairLex.Pairs V w := by
  intro z m
  obtain ⟨x,y,q,p⟩ := (e _).mp m
  exact ⟨x,y,q,point_ord oa ob p⟩

theorem pair_total (H : HeadData V) (pw : PairLex.Pairs V w) (m : Mem V x w)
    (n : Mem V y w) : PairLex.Lt V x y ∨ x = y ∨ PairLex.Lt V y x := by
  obtain ⟨i,j,p,oi,oj⟩ := pw x m
  obtain ⟨u,v,q,ou,ov⟩ := pw y n
  rw [PairLex.lt p q,PairLex.lt q p]
  rcases PacketTower.compare H oi ou with l|rfl|l
  · exact .inl (.inl l)
  · rcases PacketTower.compare H oj ov with l|rfl|l
    · exact .inl (.inr ⟨rfl,l⟩)
    · exact .inr (.inl (Val.Bounded.pair_unique H p q))
    · exact .inr (.inr (.inr ⟨rfl,l⟩))
  · exact .inr (.inr (.inl l))

structure Ranking (V : ℕ → U → U → Prop) (w r g b : U) : Prop where
  dom : Graph.OnDomain V g w
  onto : Graph.Onto V g b
  good : SetRank.Good V w r g
  edges : PairLex.Edges V w r
  pairs : PairLex.Pairs V w

namespace Ranking
variable (D : Ranking V w r g b)
include D

theorem pred (h : Graph.Entry V g x y) (z : U) :
    Mem V z y ↔ ∃ u, PairLex.Lt V u x ∧ Graph.Entry V g u z := by
  rw [(D.good _ _ h).2.2]
  exact exists_congr fun u => ⟨fun ⟨_,l,t⟩ => ⟨((D.edges _ _).mp l).2.2,t⟩,
    fun ⟨l,t⟩ => ⟨(D.good _ _ t).1,(D.edges _ _).mpr
      ⟨(D.good _ _ t).1,(D.good _ _ h).1,l⟩,t⟩⟩

theorem trans (h : Graph.Entry V g x y) : Head.Trans V y := by
  intro u m v n
  obtain ⟨i,l,e⟩ := (D.pred h _).mp m
  obtain ⟨j,k,t⟩ := (D.pred e _).mp n
  exact (D.pred h _).mpr ⟨j,PairLex.trans D.pairs (D.good _ _ t).1 (D.good _ _ e).1
    (D.good _ _ h).1 k l,t⟩

theorem ord : Head.Ord V b := by
  constructor
  · intro z m v n
    obtain ⟨i,h⟩ := (D.onto _).mp m
    obtain ⟨j,_,e⟩ := (D.pred h _).mp n
    exact (D.onto _).mpr ⟨_,e⟩
  intro z m
  obtain ⟨i,h⟩ := (D.onto _).mp m
  exact D.trans h

theorem inj (H : HeadData V) (h : Graph.Entry V g x z) (e : Graph.Entry V g y z) : x = y := by
  rcases pair_total H D.pairs (D.good _ _ h).1 (D.good _ _ e).1 with l|l|l
  · exact (Canonical.irreflexive H _ ((D.pred e _).mpr ⟨_,l,h⟩)).elim
  · exact l
  · exact (Canonical.irreflexive H _ ((D.pred h _).mpr ⟨_,l,e⟩)).elim

theorem iso (H : HeadData V) (h : Draws V w (Thin.Index.Point V mul a c)) :
    Thin.Index.Iso V mul a c b := by
  refine ⟨g,?_,?_,?_,?_⟩
  · intro z m
    obtain ⟨p,y,t,u⟩ := D.dom.1 _ m
    obtain ⟨i,j,l,e⟩ := (h _).mp t
    exact ⟨i,j,y,e,(D.onto _).mpr ⟨p,_,m,u⟩,p,l,u⟩
  · intro i j t
    obtain ⟨p,hp⟩ := pair_exists H i j
    obtain ⟨y,⟨z,m,v⟩,_⟩ := D.dom.2 p ((h _).mpr ⟨i,j,hp,t⟩)
    exact ⟨y,z,m,p,hp,v⟩
  · intro y m
    obtain ⟨p,z,u,e⟩ := (D.onto _).mp m
    obtain ⟨i,j,l,_⟩ := (h _).mp (D.good _ _ ⟨z,u,e⟩).1
    exact ⟨i,j,z,u,p,l,e⟩
  rintro i j y ⟨z,m,v,l,r⟩ t u s ⟨z',m',v',l',r'⟩
  have d : Graph.Entry V g v y := ⟨z,m,r⟩
  have e : Graph.Entry V g v' s := ⟨z',m',r'⟩
  constructor
  · constructor
    · rintro rfl
      obtain rfl := D.inj H d e
      exact l.injective l'
    rintro ⟨rfl,rfl⟩
    obtain rfl := Val.Bounded.pair_unique H l l'
    obtain ⟨_,_,q⟩ := D.dom.2 _ (D.good _ _ d).1
    exact (q _ d).trans (q _ e).symm
  rw [D.pred e]
  constructor
  · rintro ⟨x,k,p⟩
    obtain rfl := D.inj H d p
    exact (PairLex.lt l l').mp k
  exact fun k => ⟨_,(PairLex.lt l l').mpr k,d⟩

#print axioms iso
end Ranking
end OmegaY.PTO.Gap.Thin.HeadClock
