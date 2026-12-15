import OneYTruth.BareGap.Theory
import OneYTruth.Gap.NameMargin

/-! # Arithmetic of internal old ordinals
We use replacement only in the old head. The product chart constructed
there is a literal set of pairs, and the order comparison also holds in
the outer structure, even when its ordinals are externally ill-founded. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO.ACA.Second Reduct Function Formula
variable {U : Type} {V : ℕ → U → U → Prop} {a b w r x y : U}

theorem old_succ (H : HeadData V) (m : Mem V x H.height) :
    ∃ y, Mem V y H.height ∧ Check.Succ V x y := by
  let u : Old V := ⟨x,((H.ordinals _).mp m).1⟩
  obtain ⟨v,e⟩ := Canonical.successor H u
  refine ⟨v.val,(H.height_iff v).mpr (Canonical.ord_succ ((H.height_iff u).mp m) e),?_⟩
  intro z
  constructor
  · intro t
    exact ((e ⟨z,H.closed v.property t⟩).mp t).imp id (congrArg Subtype.val)
  rintro (t|rfl)
  · exact (e ⟨z,H.closed u.property t⟩).mpr (.inl t)
  exact (e u).mpr (.inr rfl)

/-- A clean graph for every ordinal-pair collapse in a head. -/
theorem rank_graph (M : Head.Model V) (p : PairLex.Pairs V w) (e : PairLex.Edges V w r) :
    ∃ g, Graph.OnDomain V g w ∧ ∀ x y, Graph.Entry V g x y ↔ SetRank.Value V w r x y := by
  have m := PairLex.minima M p e
  have fresh : ∀ j, (SetRank.value 5).free false j → j = 0 ∨ j = 5 ∨ 6 ≤ j := by
    intro j h
    by_contra! n
    exact SetRank.value_fresh j 5 n.2.2 n.1 n.2.1 h
  have f (x) (h : Mem V x w) : ∃ y, ∀ z, SetRank.Value V w r x z ↔ z = y := by
    obtain ⟨y,t⟩ := SetRank.total M m h
    exact ⟨y,fun z => ⟨fun l => SetRank.unique M m l t,fun l => l.symm ▸ t⟩⟩
  obtain ⟨g,d,h⟩ := Image.graph M _ (SetRank.value_matrix 5) fresh (SetRank.marked w r)
    w (SetRank.Value V w r)
    (by intro x y
        simp (disch := decide) only [SetRank.marked,SetRank.value_real,update_of_ne,update_self]) f
  exact ⟨g,d,fun x y => (h x y).trans ⟨And.right,fun u => ⟨u.mem,u⟩⟩⟩

theorem old_product (H : HeadData V) (ma : Mem V a H.height) (mb : Mem V b H.height) :
    ∃ c, Mem V c H.height ∧ Index.Times V a b c := by
  let A : Old V := ⟨a,((H.ordinals _).mp ma).1⟩
  let B : Old V := ⟨b,((H.ordinals _).mp mb).1⟩
  obtain ⟨w,d⟩ := TestGraphs.product H.model B A
  have p : PairLex.Pairs (part V) w := by
    intro z m
    obtain ⟨i,u,j,v,q⟩ := (d _).mp m
    exact ⟨_,_,q,PairLex.member_ord ((H.height_iff B).mp mb) u,
      PairLex.member_ord ((H.height_iff A).mp ma) v⟩
  obtain ⟨r,e⟩ := PairLex.edges H.model w
  obtain ⟨C,h⟩ := PairLex.height H.model p e
  have co := PairLex.Size.ord H.model p (y := C) ⟨r,e,h⟩
  have mc := (H.height_iff C).mpr co
  obtain ⟨g,dom,rank⟩ := rank_graph H.model p e
  have dm := (Image.onDomain_part H g w).mp dom
  have draws : HeadClock.Draws V w.val (Index.Point V true a b) := by
    intro z
    constructor
    · intro m
      obtain ⟨i,u,j,v,q⟩ := (d ⟨z,H.closed w.property m⟩).mp m
      exact ⟨_,_,(Image.pair_part H _ _ _).mp q,u,v⟩
    rintro ⟨i,j,q,mi,mj⟩
    let I : Old V := ⟨i,H.closed B.property mi⟩
    let J : Old V := ⟨j,H.closed A.property mj⟩
    obtain ⟨z',q'⟩ := Image.pair H.model I J
    have m : Mem V z'.val w.val := (d z').mpr ⟨I,mi,J,mj,q'⟩
    exact (Val.Bounded.pair_unique H q ((Image.pair_part H _ _ _).mp q')).symm ▸ m
  have onto : Graph.Onto V g.val C.val := by
    intro y
    constructor
    · intro m
      let Y : Old V := ⟨y,H.closed C.property m⟩
      obtain ⟨x,t⟩ := (h Y).mp m
      exact ⟨_,(Image.entry_part H g x Y).mp ((rank x Y).mpr t)⟩
    rintro ⟨x,k⟩
    obtain ⟨u,v⟩ := Image.old_coords H g k
    exact (h ⟨y,v⟩).mpr ⟨⟨x,u⟩,(rank _ _).mp ((Image.entry_part H _ _ _).mpr k)⟩
  have pairsl := HeadClock.point_pairs ((H.ordinals _).mp ma).2 ((H.ordinals _).mp mb).2 draws
  have edges : PairLex.Edges V w.val r.val := by
    have side (x y : Old V) :
        PairLex.Lt (part V) x y ↔ PairLex.Lt V x.val y.val := by
      constructor
      · rintro ⟨i,j,k,l,q,t,f⟩
        exact ⟨_,_,_,_,(Image.pair_part H _ _ _).mp q,(Image.pair_part H _ _ _).mp t,
          f.imp id (fun u => ⟨congrArg Subtype.val u.1,u.2⟩)⟩
      rintro ⟨i,j,k,l,q,t,f⟩
      have pairOld {z : Old V} {u v} (p : Graph.Pair V z.val u v) :
          ∃ a b : Old V, Graph.Pair (part V) z a b ∧ a.val = u ∧ b.val = v := by
        obtain ⟨s,m,n⟩ := p.coords.mpr (.inl (rfl : u = u))
        obtain ⟨d,k,l⟩ := p.coords.mpr (.inr (rfl : v = v))
        exact ⟨⟨_,H.closed (H.closed z.property m) n⟩,⟨_,H.closed (H.closed z.property k) l⟩,
          (Image.pair_part H _ _ _).mpr p,rfl,rfl⟩
      obtain ⟨i',j',p,rfl,rfl⟩ := pairOld q
      obtain ⟨k',l',s,rfl,rfl⟩ := pairOld t
      exact ⟨_,_,_,_,p,s,f.imp id (fun u => ⟨Subtype.ext u.1,u.2⟩)⟩
    intro x y
    constructor
    · intro t
      obtain ⟨u,v⟩ := Image.old_coords H r t
      obtain ⟨mx,my,l⟩ := (e ⟨x,u⟩ ⟨y,v⟩).mp ((Image.entry_part H _ _ _).mpr t)
      exact ⟨mx,my,(side _ _).mp l⟩
    rintro ⟨mx,my,l⟩
    let X : Old V := ⟨x,H.closed w.property mx⟩
    let Y : Old V := ⟨y,H.closed w.property my⟩
    exact (Image.entry_part H _ X Y).mp ((e X Y).mpr ⟨mx,my,(side X Y).mpr l⟩)
  have good : SetRank.Good V w.val r.val g.val := by
    intro x y t
    obtain ⟨u,v⟩ := Image.old_coords H g t
    let X : Old V := ⟨x,u⟩
    let Y : Old V := ⟨y,v⟩
    have val := (rank X Y).mp ((Image.entry_part H _ X Y).mpr t)
    refine ⟨val.mem,fun i m _ => ?_,fun j => ?_⟩
    · obtain ⟨z,k,_⟩ := dm.2 i m
      exact ⟨_,k⟩
    have pred := SetRank.Value.predecessors H.model (PairLex.minima H.model p e) val
    constructor
    · intro m
      let J : Old V := ⟨j,H.closed Y.property m⟩
      obtain ⟨i,mi,f,l⟩ := (pred J).mp m
      exact ⟨_,mi,(Image.entry_part H _ _ _).mp f,(Image.entry_part H _ _ _).mp ((rank _ _).mpr l)⟩
    rintro ⟨i,mi,f,l⟩
    let I : Old V := ⟨i,H.closed w.property mi⟩
    let J : Old V := ⟨j,(Image.old_coords H g l).2⟩
    exact (pred J).mpr ⟨I,mi,(Image.entry_part H _ I X).mpr f,
      (rank _ _).mp ((Image.entry_part H _ I J).mpr l)⟩
  have rr : HeadClock.Ranking V w.val r.val g.val C.val := ⟨dm,onto,good,edges,pairsl⟩
  exact ⟨_,mc,((H.ordinals _).mp ma).2,((H.ordinals _).mp mb).2,rr.ord,rr.iso H draws⟩

end OmegaY.PTO.Gap.Thin.Bare
