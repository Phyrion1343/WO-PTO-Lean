import OneYTruth.Gap.SetTreeFinite

/-!
# A set of all valuations for every domain

For a finite function we enumerate its Kuratowski pairs in the same
internal length. Thus all valuations are bounded by a single closed
set. Appending the next value is ordinary adjunction.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

variable {a b f v w x y : Obj A}

theorem finite_graph (h : Val.FunctionTo (V A) a f) : IsFinite f := by
  obtain ⟨n,t,s,_⟩ := h
  let P (i z : Obj A) := mem z f ∧ ∃ y, z = pair i y
  have p : Relation P := by
    intro X Γ i z l k
    refine (k.mem (Expr.const _ f)).and (exObj ?_)
    intro Y Δ π m y r
    exact (k.comp m).eq ((l.comp m).pair r.expr)
  have b (i z) (u : P i z) : mem i n ∧ mem z f := by
    obtain ⟨m,y,e⟩ := u
    exact ⟨s.domain (y := y) ⟨z,m,pair_iff.mpr e⟩,m⟩
  have supply (i) (m : mem i n) : ∃ z, P i z := by
    obtain ⟨y,⟨z,l,k⟩,_⟩ := s.2 _ m
    exact ⟨z,l,y,pair_iff.mp k⟩
  have single (i z u) (q : P i z) (r : P i u) : z = u := by
    obtain ⟨m,y,rfl⟩ := q
    obtain ⟨l,x,rfl⟩ := r
    exact congrArg (pair i) (s.single (entry_iff.mpr m) (entry_iff.mpr l))
  obtain ⟨g,k,e⟩ := function p b supply single
  refine ⟨_,g,t,k,fun z => ⟨fun m => ?_,fun ⟨_,q⟩ => ((e _ _).mp q).1⟩⟩
  obtain ⟨i,y,_,u⟩ := s.1 _ m
  exact ⟨i,(e _ _).mpr ⟨m,y,pair_iff.mp u⟩⟩

theorem Closed.valuation (d : Closed b) (a₀ : mem a b) (w₀ : mem (omega A) b)
    (f₀ : Val.FunctionTo (V A) a f) : mem f b := by
  refine d.finite ?_ (finite_graph f₀)
  obtain ⟨n,k,onF,values⟩ := f₀
  obtain ⟨i,rfl⟩ := (numbers A _).mp ((SetTree.finite _).mp k)
  intro z m
  obtain ⟨t,y,l,p⟩ := onF.1 _ m
  obtain ⟨j,_,rfl⟩ := (below_num _ _ _).mp l
  rw [pair_iff.mp p]
  exact d.pair (d.trans _ w₀ _ ((numbers A _).mpr ⟨_,rfl⟩))
    (d.trans _ a₀ _ (values _ _ ⟨z,m,p⟩))

theorem empty_fn (a : Obj A) : Val.FunctionTo (V A) a (num A A.raw.zero) := by
  refine ⟨_,(finite _).mpr ((numbers A _).mpr ⟨A.raw.zero,rfl⟩),
    ⟨fun z t => (zero A z t).elim,fun z t => (zero A z t).elim⟩,?_⟩
  rintro _ _ ⟨z,t,_⟩
  exact (zero A z t).elim

theorem adjoin_entry {n : Obj A} (h : Adjoin v (pair n x) w) (i z : Obj A) :
    Graph.Entry (V A) w i z ↔ Graph.Entry (V A) v i z ∨ i = n ∧ z = x := by
  rw [entry_iff,entry_iff,h]
  exact or_congr Iff.rfl ⟨fun e =>
    (pair_iff.mpr (rfl : pair i z = _)).injective (pair_iff.mpr e),
    fun ⟨e,f⟩ => by rw [e,f]⟩

theorem append (h : Val.FunctionTo (V A) a v) (l : mem x a) :
    ∃ w, Val.FunctionTo (V A) a w ∧ Val.Append (V A) v x w := by
  obtain ⟨n,k,onV,r⟩ := h
  obtain ⟨i,rfl⟩ := (numbers A _).mp ((SetTree.finite _).mp k)
  obtain ⟨w,s⟩ := adjoin v (pair (num A i) x)
  have add : Val.Append (V A) v x w :=
    ⟨_,k,onV,⟨_,(s _).mpr (.inr rfl),pair_iff.mpr rfl⟩,
      fun z => (s z).trans (or_congr Iff.rfl pair_iff.symm)⟩
  refine ⟨w,⟨num A (A.raw.S i),(finite _).mpr ((numbers A _).mpr ⟨_,rfl⟩),
    ⟨?_,?_⟩,?_⟩,add⟩
  · intro z t
    rcases (s _).mp t with m|rfl
    · obtain ⟨u,y,a,p⟩ := onV.1 _ m
      exact ⟨u,y,(successor _ _ _).mpr (.inl a),p⟩
    exact ⟨_,_,(successor _ _ _).mpr (.inr rfl),pair_iff.mpr rfl⟩
  · intro z m
    rcases (successor _ _ _).mp m with t|rfl
    · obtain ⟨u,e,single⟩ := onV.2 _ t
      refine ⟨u,(adjoin_entry s _ _).mpr (.inl e),fun y k => ?_⟩
      rcases (adjoin_entry s _ _).mp k with a|⟨rfl,_⟩
      · exact single y a
      exact (irrefl _ t).elim
    refine ⟨x,(adjoin_entry s _ _).mpr (.inr ⟨rfl,rfl⟩),fun y t => ?_⟩
    rcases (adjoin_entry s _ _).mp t with a|⟨_,e⟩
    · exact (irrefl _ (onV.domain a)).elim
    exact e
  intro u y e
  rcases (adjoin_entry s _ _).mp e with a|⟨_,rfl⟩
  · exact r _ _ a
  exact l

theorem domain (a : Obj A) : ∃ v, Val.Domain (V A) a v := by
  obtain ⟨b,m,h⟩ := closed (double a (omega A))
  have p : Property (Val.FunctionTo (V A) a) := fun q => (Expr.const _ a).functionTo q
  obtain ⟨v,e⟩ := p.separate b
  have bound (f) (t : Val.FunctionTo (V A) a f) : mem f b :=
    h.valuation (h.trans _ m _ ((mem_double _ _ _).mpr (.inl rfl)))
      (h.trans _ m _ ((mem_double _ _ _).mpr (.inr rfl))) t
  have k (f) : mem f v ↔ Val.FunctionTo (V A) a f :=
    (e f).trans (and_iff_right_of_imp (bound f))
  refine ⟨v,k,⟨_,(k _).mpr (empty_fn a),zero A⟩,?_⟩
  intro f s x t
  obtain ⟨w,u,l⟩ := append ((k _).mp s) t
  exact ⟨w,(k _).mpr u,l⟩

#print axioms domain

end OmegaY.PTO.Gap.SetTree
