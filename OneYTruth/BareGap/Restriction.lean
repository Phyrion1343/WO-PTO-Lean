import OneYTruth.BareGap.Old
import OneYTruth.Gap.NamePrefix

/-! # From one global open history to all required closed histories
The cuts are made by bounded separation from the original two graphs.
There is no use of outer replacement, or of an external well order on
the old ordinals. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open Reduct PacketTower BoundedDef Levels
variable {U : Type} {V : ℕ → U → U → Prop}
  {a b c N R l t x : U} {n : ℕ}

theorem restrict_chart (H : HeadData V) (A : PacketTower.Chart V true a N c) (o : Head.Ord V N)
    (p : Index.Row V A.graph R l t) : Prefix V a R l t := by
  have mt := (A.clean.typed p).2
  have mR := (A.clean.typed p).1.1
  obtain ⟨w,h⟩ := parts H A.graph
  have defn : BoundedDef.Def V {id} (fun z => ∃ u, Mem V u w ∧ ∃ y, Mem V y t ∧ Graph.Pair V z u y) :=
    exists_mem (.const w) (exists_mem (.const t) (pair ((ident.fst id).fst id)
      ((Term.snd _ id).fst id) (Term.snd _ id)))
  obtain ⟨g,cut⟩ := HeadClock.sliced H A.graph defn
  have same (i j r) : Index.Row V g i j r ↔ Index.Row V A.graph i j r ∧ Mem V r t := by
    constructor
    · rintro ⟨z,m,u,q,k⟩
      obtain ⟨d,_,_,y,ys,v⟩ := (cut _).mp m
      obtain ⟨_,rfl⟩ := k.injective v
      exact ⟨⟨z,d,u,q,k⟩,ys⟩
    rintro ⟨⟨z,m,u,q,k⟩,r⟩
    exact ⟨z,(cut _).mpr ⟨m,u,(h _ m _ _ k).1,_,r,k⟩,u,q,k⟩
  refine ⟨PairLex.member_ord A.ord mt,g,?_,?_,?_,?_⟩
  · intro z m
    have v := ((cut _).mp m).1
    obtain ⟨i,j,r,f,_,d⟩ := A.clean z v
    have e := (same _ _ _).mp ⟨z,m,d⟩
    exact ⟨i,j,r,⟨f.2,(A.cmp _ _ _ e.1 _ _ _ p).2.mp e.2⟩,e.2,d⟩
  · rintro i j ⟨mj,bef⟩
    have mi : Mem V i N := by
      rcases bef with q|⟨rfl,_⟩
      · exact o.1 _ mR _ q
      exact mR
    obtain ⟨r,q⟩ := A.total i j ⟨mi,mj⟩
    exact ⟨_,(same _ _ _).mpr ⟨q,(A.cmp _ _ _ q _ _ _ p).2.mpr bef⟩⟩
  · intro r m
    obtain ⟨i,j,q⟩ := A.onto _ (A.ord.1 _ mt _ m)
    exact ⟨i,j,(same _ _ _).mpr ⟨q,m⟩⟩
  exact fun _ _ _ h _ _ _ q => A.cmp _ _ _ ((same _ _ _).mp h).1 _ _ _ ((same _ _ _).mp q).1

theorem local_clock (H : HeadData V) (hN : Check.NatAt V n N)
    (op : Index.Times V H.height N c) (j : ℕ) (hj : j < n-1) (q : U)
    (mq : Mem V q H.height) :
    ∃ t, Mem V t c ∧ Through V t H.height ∧ Clock V H.height H.omega (j+1) q t := by
  obtain ⟨A⟩ := chart op
  obtain ⟨R,r,_⟩ := Check.in_omega H (j+1)
  obtain ⟨z,hz,_⟩ := Check.in_omega H 0
  have mr := HeadClock.num_mem H r hN (by omega)
  have mz := HeadClock.num_mem H hz r (by omega)
  have ow := Canonical.omega_below H
  obtain ⟨d,md,h⟩ := old_product H ow ow
  obtain ⟨u,mu,p⟩ := old_succ H mq
  obtain ⟨y,my,e⟩ := old_product H md mu
  obtain ⟨s,ms,v⟩ := old_succ H my
  obtain ⟨l,ml,w⟩ := old_succ H ms
  obtain ⟨t,pt⟩ := A.total R l ⟨mr,ml⟩
  have mt := (A.clean.typed pt).2
  have ot := PairLex.member_ord A.ord mt
  have sub : PacketTower.Below V H.height t :=
    column H A H.height_ord (i := z) (fun _ m => ⟨op.2.1.1 _ mr _ mz,m⟩) ot
      (fun _ _ _ f => (A.cmp _ _ _ f _ _ _ pt).2.mpr (.inl mz))
  refine ⟨t,mt,?_,R,d,u,y,s,l,r,h,p,e,v,w,ml,restrict_chart H A op.2.1 pt⟩
  by_cases m : Mem V H.height t
  · exact .inl m
  exact .inr (HeadClock.initial_eq H ot H.height_ord.1 sub m).symm

theorem Global.localSupply {H : HeadData V} (gl : Global H n) : LocalSupply H n := by
  obtain ⟨N,c,g,z,hN,op,s,anc⟩ := gl
  refine ⟨z,fun j hj q mq => ?_⟩
  obtain ⟨t,m,e,clk⟩ := local_clock H hN op j hj q mq
  obtain ⟨k,b,sl,h,u⟩ := s.cut H m
  refine ⟨t,k,b,clk,h,?_,u⟩
  rcases anc with ⟨rfl,_⟩|⟨v,w,r⟩
  · exact (Canonical.irreflexive H _ (e.down h.1 m)).elim
  exact ⟨v,w,(sl.same e _ _ _).mp r⟩

end OmegaY.PTO.Gap.Thin.Bare
