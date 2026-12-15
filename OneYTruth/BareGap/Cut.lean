import OneYTruth.BareGap.Spectrum
import OneYTruth.Gap.PacketExtract

/-! # Restriction at an arbitrary smaller positive number of blocks
This file proves the endpoint at one block, including the equality of
carriers there. For a proper cut it removes the terminal satisfaction
row from the closed history by bounded separation. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO.ACA.Second Reduct Formula Function Levels PacketTower BoundedDef
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N n m : ℕ} {a b c g z i t l j : U}

theorem height_open (H : HeadData V) : PacketTower.Open V H.height := by
  intro x m
  obtain ⟨y,h,k⟩ := Canonical.limit H x m
  exact ⟨y,k,h⟩

theorem one_right (H : HeadData V) (one : Check.NatAt V 1 b)
    (op : Index.Times V a b c) : c = a := by
  obtain ⟨y,v,p⟩ := one
  have my (i) (e : Mem V i b) : i = y := ((p i).mp e).resolve_left (v _)
  obtain ⟨A⟩ := chart op
  have ac := column H A op.1 (i := y) (fun _ l => ⟨(p _).mpr (.inr rfl),l⟩)
    A.ord (fun _ _ _ r => (A.clean.typed r).2)
  have ca : PacketTower.Below V c a := by
    apply emb H A.ord op.1 (fun x j => Index.Row V A.graph y j x)
      (PacketTower.row H A.graph (.const y) (Term.snd _ _) (ident.fst id))
    · intro x h
      obtain ⟨i,j,r⟩ := A.onto _ h
      obtain rfl := my _ (A.clean.typed r).1.1
      exact ⟨_,(A.clean.typed r).1.2,r⟩
    exact fun _ _ l _ _ _ r q =>
      ((A.cmp _ _ _ r _ _ _ q).2.mp l |>.resolve_left (Canonical.irreflexive H _)).2
  exact Check.ext H _ _ fun x => ⟨ca x,ac x⟩

theorem one_left (H : HeadData V) (one : Index.One V a)
    (op : Index.Times V a b c) : c = b := by
  obtain ⟨y,v,p⟩ := one
  have my (i) (e : Mem V i a) : i = y := ((p i).mp e).elim id id
  obtain ⟨A⟩ := chart op
  have bc := prod_right H op ((p y).mpr (.inr rfl))
  have cb : PacketTower.Below V c b := by
    apply emb H A.ord op.2.1 (fun x j => Index.Row V A.graph j y x)
      (PacketTower.row H A.graph (Term.snd _ _) (.const y) (ident.fst id))
    · intro x h
      obtain ⟨i,j,r⟩ := A.onto _ h
      obtain rfl := my _ (A.clean.typed r).1.2
      exact ⟨_,(A.clean.typed r).1.1,r⟩
    exact fun _ _ l _ _ _ r q =>
      ((A.cmp _ _ _ r _ _ _ q).2.mp l).resolve_right (fun u => Canonical.irreflexive H _ u.2)
  exact Check.ext H _ _ fun x => ⟨cb x,bc x⟩

theorem unit_power (H : HeadData V) (op : Index.Power V 1 a b) : b = a := by
  obtain ⟨_,⟨_,t⟩,u⟩ := op
  exact one_left H t u

theorem Global.one_iff (H : HeadData V) : Global H 1 ↔
    ∃ N g, Check.NatAt V 1 N ∧ Index.Times V H.height N H.height ∧
      Strict V H.height g H.carrier := by
  constructor
  · rintro ⟨N,c,g,z,k,t,s,p⟩
    obtain rfl := one_right H k t
    rcases p with ⟨_,rfl⟩|⟨v,w,r⟩
    · exact ⟨N,g,k,t,s⟩
    exact (Canonical.irreflexive H _ (s.pre r)).elim
  rintro ⟨N,g,k,t,s⟩
  exact ⟨N,_,g,_,k,t,s,.inl ⟨rfl,rfl⟩⟩

theorem above_height (H : HeadData V) (num : Check.NatAt V n b)
    (p : 1 < n) (op : Index.Times V H.height b c) : Mem V H.height c := by
  obtain ⟨A⟩ := chart op
  obtain ⟨o,ho,_⟩ := Check.in_omega H 1
  obtain ⟨z,mz,hz⟩ := zero H
  have m := HeadClock.num_mem H ho num p
  obtain ⟨d,r⟩ := A.total o z ⟨m,H.height_ord.1 _ (Canonical.omega_below H) _ mz⟩
  have e := one_right H ho (HeadClock.cut_product H A op.1 op.2.1 r hz)
  exact e ▸ (A.clean.typed r).2

theorem drop_last (H : HeadData V) (h : History.Runs V c g z)
    (o : PacketTower.Open V c) (e : ¬Vacant V c) :
    ∃ k, Strict V c k z ∧ ∀ i, Mem V i c → History.Same V g k i := by
  let p := Thin.bounded 8 10 (Val.Bounded.every 9 0 (bel 8 9))
  have small : Matrix true p := .bd _ _ (by decide) (Val.Bounded.every_small (by decide) (.mem _ _))
  have fresh : ¬p.free false 2 := by simp [p,Thin.bounded,Val.Bounded.every,bel,free]
  let σ : ℕ → U := update (fun _ => g) 10 c
  obtain ⟨k,cut⟩ := Canonical.separate H p small fresh σ
  simp (disch := decide) only [p,Thin.bounded,Val.Bounded.every_real,Real,bel,σ,update_of_ne,
    update_self] at cut
  change ∀ x, Mem V x k ↔ Mem V x g ∧ ∃ j, Mem V j c ∧ Points V x j at cut
  have same (i) (m : Mem V i c) : History.Same V g k i := by
    intro a v t
    constructor
    · rintro ⟨y,b,q⟩
      exact ⟨y,(cut _).mpr ⟨b,i,m,q.points⟩,q⟩
    rintro ⟨y,b,q⟩
    exact ⟨y,((cut _).mp b).1,q⟩
  have past : History.Past V c k := by
    refine ⟨?_,?_,?_⟩
    · intro y m
      obtain ⟨b,i,n,r⟩ := (cut _).mp m
      obtain ⟨j,a,v,t,_,q⟩ := h.2.1 _ b
      obtain rfl := q.key r
      exact ⟨_,_,_,_,n,q⟩
    · intro i m
      obtain ⟨a,v,t,q⟩ := h.2.2.1 _ (.inl m)
      exact ⟨_,_,_,(same _ m _ _ _).mp q⟩
    rintro i a v t ⟨y,m,q⟩
    obtain ⟨b,j,n,r⟩ := (cut _).mp m
    obtain rfl := q.key r
    exact History.check_move (h.2.2.2.1 _ _ _ _ ⟨y,b,q⟩) (.inl n)
      (fun _ l => same _ (l.elim (h.1.1 _ n _) (fun u => u.symm ▸ n)))
  have lim : ¬∃ i, Levels.Before V i c := by
    rintro ⟨i,mi,u⟩
    obtain ⟨j,l,m⟩ := o i mi
    rcases u j m with p|rfl
    · exact Canonical.irreflexive H i (h.1.2 _ mi _ p _ l)
    exact Canonical.irreflexive H _ l
  obtain ⟨v,t,r⟩ := h.2.2.2.2
  refine ⟨k,⟨h.1,past.1,past.2.1,past.2.2,?_⟩,same⟩
  intro x
  rw [(h.2.2.2.1 _ _ _ _ r).2.2.2.2.1 ⟨e,lim⟩ x]
  constructor
  · rintro ⟨i,m,a,w,s,q,y⟩
    exact ⟨_,_,_,_,(same _ m _ _ _).mp q,y⟩
  rintro ⟨i,a,w,s,q,y⟩
  have b := past.below q
  exact ⟨i,b,_,_,_,(same _ b _ _ _).mpr q,y⟩

/-- A later closed history supplies the bare cut, including its
literal n-block set chart. -/
theorem smaller_global (H : HeadData V) (hn : 0 < n) (num : Check.NatAt V n b)
    (mb : Mem V b l) (op : Index.Times V H.height l c)
    (h : History.Runs V c g z) {v T : U}
    (r : Levels.Row V g H.height H.carrier v T) : Global H n := by
  obtain ⟨A⟩ := chart op
  obtain ⟨u,mu,hu⟩ := zero H
  have zu := H.height_ord.1 _ (Canonical.omega_below H) _ mu
  obtain ⟨d,rp⟩ := A.total b u ⟨mb,zu⟩
  have small := HeadClock.cut_product H A op.1 op.2.1 rp hu
  have md := (A.clean.typed rp).2
  obtain ⟨x,w,s,q⟩ := h.2.2.1 d (.inl md)
  obtain ⟨k,f,j⟩ := History.restrict H h q
  have non : ¬Vacant V d := by
    obtain ⟨B⟩ := chart small
    obtain ⟨z,hz,_⟩ := Check.in_omega H 0
    obtain ⟨_,l⟩ := B.total z u ⟨HeadClock.num_mem H hz num hn,zu⟩
    exact fun e => e _ (B.clean.typed l).2
  obtain ⟨g',s',eq⟩ := drop_last H j (prod_open small (height_open H)) non
  refine ⟨b,d,g',x,num,small,s',?_⟩
  rcases Nat.eq_or_lt_of_le hn with en|lt
  · subst n
    have e := one_right H num small
    have ra := (f.same (.inr e.symm) _ _ _).mp r
    exact .inl ⟨e,(j.2.2.2.1 _ _ _ _ ((f.same (.inr rfl) _ _ _).mp q)).2.1 _ _ _
      (show Levels.Row V k d H.carrier v T from e.symm ▸ ra) |>.1.symm⟩
  have m := above_height H num lt small
  exact .inr ⟨_,_,(eq _ m _ _ _).mp ((f.same (.inl m) _ _ _).mp r)⟩

end OmegaY.PTO.Gap.Thin.Bare
