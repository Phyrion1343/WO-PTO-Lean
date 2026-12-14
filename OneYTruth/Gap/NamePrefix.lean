import OneYTruth.Gap.NameLargeSum

/-! # Actual initial segments of certified sums and products -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}

open PacketTower
variable {n : Bool}

theorem cut_chart (H : HeadData V) (A : PacketTower.Chart V mul a b c) (od : Head.Ord V d)
    (oe : Head.Ord V e) {i j : U} (p : Thin.Index.Row V A.graph i j s)
    (legal : ∀ u v, Thin.Index.Point V n d e u v ↔
      Thin.Index.Point V mul a b u v ∧ Thin.Index.Before V u v i j) :
    Thin.Index.Op V n d e s := by
  obtain ⟨w,h⟩ := parts H A.graph
  have defn : Def V {id} (fun z => ∃ u, Mem V u w ∧ ∃ y, Mem V y s ∧ Graph.Pair V z u y) :=
    exists_mem (.const w) (exists_mem (.const s) (pair ((ident.fst id).fst id)
      ((Term.snd _ id).fst id) (Term.snd _ id)))
  obtain ⟨g,t⟩ := sliced H A.graph defn
  have same (u v r) : Thin.Index.Row V g u v r ↔ Thin.Index.Row V A.graph u v r ∧ Mem V r s := by
    constructor
    · rintro ⟨z,m,l,q,k⟩
      obtain ⟨d,_,_,y,ys,r⟩ := (t _).mp m
      obtain ⟨_,rfl⟩ := k.injective r
      exact ⟨⟨z,d,l,q,k⟩,ys⟩
    rintro ⟨⟨z,m,l,q,k⟩,r⟩
    exact ⟨z,(t _).mpr ⟨m,l,(h _ m _ _ k).1,_,r,k⟩,l,q,k⟩
  have os := PairLex.member_ord A.ord (A.clean.typed p).2
  refine ⟨od,oe,os,g,?_,?_,?_,?_⟩
  · intro z m
    have v := ((t _).mp m).1
    obtain ⟨u,w,r,l,_,b⟩ := A.clean z v
    have e := (same _ _ _).mp ⟨z,m,b⟩
    exact ⟨_,_,_,(legal _ _).mpr ⟨l,(A.cmp _ _ _ e.1 _ _ _ p).2.mp e.2⟩,e.2,b⟩
  · intro u v h
    obtain ⟨d,e⟩ := (legal _ _).mp h
    obtain ⟨x,m⟩ := A.total _ _ d
    exact ⟨x,(same _ _ _).mpr ⟨m,(A.cmp _ _ _ m _ _ _ p).2.mpr e⟩⟩
  · intro r m
    obtain ⟨u,v,t⟩ := A.onto _ (A.ord.1 _ (A.clean.typed p).2 _ m)
    exact ⟨u,v,(same _ _ _).mpr ⟨t,m⟩⟩
  exact fun _ _ _ h _ _ _ t => A.cmp _ _ _ ((same _ _ _).mp h).1 _ _ _ ((same _ _ _).mp t).1

theorem cut_product (H : HeadData V) (A : PacketTower.Chart V true a b c)
    (oa : Head.Ord V a) (ob : Head.Ord V b) (p : Thin.Index.Row V A.graph i j s)
    (e : Thin.Index.Zero V j) : Thin.Index.Times V a i s := by
  obtain ⟨m,_⟩ := (A.clean.typed p).1
  refine cut_chart H A oa (PairLex.member_ord ob m) p ?_
  intro x y
  exact ⟨fun h => ⟨⟨ob.1 _ m _ h.1,h.2⟩,.inl h.1⟩,
    fun h => ⟨h.2.resolve_right (fun t => e _ t.2),h.1.2⟩⟩

theorem cut_sum (H : HeadData V) (A : PacketTower.Chart V false a b c)
    (oa : Head.Ord V a) (ob : Head.Ord V b) (p : Thin.Index.Row V A.graph i j s)
    (e : Thin.Index.One V i) : Thin.Index.Plus V a j s := by
  have m : Mem V j b := by
    rcases (A.clean.typed p).1 with l|l
    · exact (l.1 _ (zero_in_one H l.1 e)).elim
    exact l.2
  refine cut_chart H A oa (PairLex.member_ord ob m) p ?_
  intro x y
  constructor
  · rintro (⟨t,s⟩|⟨t,s⟩)
    · exact ⟨.inl ⟨t,s⟩,.inl (zero_in_one H t e)⟩
    exact ⟨.inr ⟨t,ob.1 _ m _ s⟩,.inr ⟨one_eq H t e,s⟩⟩
  rintro ⟨h|h,l⟩
  · exact .inl h
  obtain rfl := one_eq H h.1 e
  exact .inr ⟨h.1,(l.resolve_left (Canonical.irreflexive H _)).2⟩

theorem chart_injective (A : PacketTower.Chart V mul a b c) {i j x y : U}
    (p : Thin.Index.Row V A.graph i j x) (q : Thin.Index.Row V A.graph i j y) : x = y :=
  (A.cmp _ _ _ p _ _ _ q).1.mpr ⟨rfl,rfl⟩

#print axioms cut_product
#print axioms cut_sum
end OmegaY.PTO.Gap.Thin.HeadClock
