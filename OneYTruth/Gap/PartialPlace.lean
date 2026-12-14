import OneYTruth.Gap.PartialRead

/-!
# Placement of local truth tables

To add one more formula inside a limit level we choose a transitive
stage containing its code, the previous table, omega, the domain and the
valuations. Two more levels contain all required ordered pairs, and
one further level contains the new table itself. No table at the limit
level or any truth set at a larger level is assumed here.
-/
namespace OmegaY.PTO.Gap.Thin.Truth.Partial
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
variable {U : Type} {V : ℕ → U → U → Prop} {a d f t b z c r s p u x y : U}

/-- Any two parameters in r occur together with three Def steps to spare. -/
def Space (V : ℕ → U → U → Prop) (r : U) :=
  ∀ x y, Mem V x r → Mem V y r → ∃ p q b c,
    Mem V x p ∧ Mem V y p ∧ Step V p q ∧ Step V q b ∧ Step V b c ∧
    ∀ z, Mem V z c → Mem V z r

theorem Space.room (H : HeadData V) (h : Space V r) : Room V r := by
  intro x y l m
  obtain ⟨p,q,b,c,u,v,e,f,g,w⟩ := h _ _ l m
  exact ⟨p,q,b,u,v,e,f,fun _ z => w _ (g.sub H z)⟩

theorem Space.code (H : HeadData V) (h : Space V r)
    (ma : Mem V a r) (md : Mem V d r) (mt : Mem V t r) (mf : Mem V f r) :
    ∃ c, Mem V c r ∧ Code V c a d t f := by
  have pair := ((h.room H).closed H).pair
  obtain ⟨x,l,g⟩ := pair _ _ ma md
  obtain ⟨y,m,u⟩ := pair _ _ mt mf
  obtain ⟨z,j,e⟩ := pair _ _ l m
  exact ⟨z,j,x,y,e,g,u⟩

theorem pair_mem (tr : Head.Trans V p) (m : Mem V z p) (h : Graph.Pair V z x y) :
    Mem V x p ∧ Mem V y p := by
  have both (u) (e : u = x ∨ u = y) : Mem V u p := by
    obtain ⟨v,t,w⟩ := h.coords.mpr e
    exact tr _ (tr _ m _ t) _ w
  exact ⟨both _ (.inl rfl),both _ (.inr rfl)⟩

theorem Code.mem (q : Code V c a d t f) (tr : Head.Trans V p) (m : Mem V c p) :
    Mem V a p ∧ Mem V d p ∧ Mem V t p ∧ Mem V f p := by
  obtain ⟨x,y,e,g,h⟩ := q
  obtain ⟨l,r⟩ := pair_mem tr m e
  exact ⟨(pair_mem tr l g).1,(pair_mem tr l g).2,pair_mem tr r h⟩

theorem Code.down (H : HeadData V) (tr : Head.Trans V p) (w : Mem V H.omega p)
    {c a d t f : Inside V p} (q : Code V c.val a.val d.val t.val f.val) :
    Code (inner V p) c a d t f := by
  obtain ⟨x,y,e,g,h⟩ := q
  obtain ⟨l,r⟩ := pair_mem tr c.property e
  let B := Inside.passage H tr w
  exact ⟨⟨x,l⟩,⟨y,r⟩,(B.pair _ _ _).mpr e,(B.pair _ _ _).mpr g,(B.pair _ _ _).mpr h⟩

theorem code_real (H : HeadData V) (tr : Head.Trans V p) (w : Mem V H.omega p)
    (C : Inside V p) (q : Code V C.val a d t f) (z : Inside V p) :
    EdgeCode.Sat (inner V p) grow (singletonEnv z C) ↔ Next V a d t f z.val := by
  obtain ⟨ma,md,mt,mf⟩ := q.mem tr C.property
  let A : Inside V p := ⟨a,ma⟩
  let D : Inside V p := ⟨d,md⟩
  let T : Inside V p := ⟨t,mt⟩
  let F : Inside V p := ⟨f,mf⟩
  have test := Code.down H tr w (c := C) (a := A) (d := D) (t := T) (f := F) q
  exact (grow_real (σ := singletonEnv z C) test).trans
    ((Inside.passage H tr w).growth H A D F T z)

theorem Space.grow (H : HeadData V) (h : Space V r) (w : Mem V H.omega r)
    (ma : Mem V a r) (md : Mem V d r) (mt : Mem V t r) (mf : Mem V f r) :
    ∃ s, Mem V s r ∧ Grow V a d f t s := by
  obtain ⟨z,m,c⟩ := h.code H ma md mt mf
  obtain ⟨p,q,b,u,l,n,e,g,j,k⟩ := h _ _ m w
  have step (x) (m : Mem V x p) := g.sub H (e.sub H m)
  have ωb := step _ n
  let C : Inside V b := ⟨z,step _ l⟩
  obtain ⟨s,ms,v⟩ := j.one C grow_matrix
  have member (x) (q : Next V a d t f x) : Mem V x b := by
    obtain ⟨_,md',mt',mf'⟩ := c.mem e.tr l
    rcases q with m'|⟨y,_,q,h,_⟩
    · exact step _ (e.tr _ mt' _ m')
    obtain ⟨u,a',q'⟩ := e.pair g mf' (e.tr _ md' _ h.1)
    exact Val.Bounded.pair_unique H q' q ▸ a'
  refine ⟨s,k _ ms,fun x => (v _).trans ?_⟩
  constructor
  · rintro ⟨x,rfl,b'⟩
    exact (code_real H j.tr ωb C c x).mp b'
  intro y
  let X : Inside V b := ⟨x,member _ y⟩
  exact ⟨X,rfl,(code_real H j.tr ωb C c X).mpr y⟩

theorem joined (H : HeadData V) (h : Step V r s) (w : Mem V H.omega r)
    (ma : Mem V a r) (md : Mem V d r) :
    ∃ t, Mem V t s ∧ Joined V a d r t := by
  let A : Inside V r := ⟨a,ma⟩
  let D : Inside V r := ⟨d,md⟩
  let B := Inside.passage H h.tr w
  obtain ⟨t,l,e⟩ := h.two A D pair_matrix
  refine ⟨t,l,fun z => (e _).trans ?_⟩
  constructor
  · rintro ⟨z,rfl,q⟩
    obtain ⟨b,u,j,k⟩ := testPair_real.mp q
    exact ⟨_,_,b.property,u.property,j,(B.part H A D b u).mp k⟩
  rintro ⟨b,u,j,k,m,l⟩
  let Z : Inside V r := ⟨z,h.tr _ k _ m⟩
  let X : Inside V r := ⟨b,j⟩
  let Y : Inside V r := ⟨u,k⟩
  exact ⟨Z,rfl,testPair_real.mpr ⟨X,Y,m,(B.part H A D X Y).mpr l⟩⟩

#print axioms Space.grow
#print axioms joined
end OmegaY.PTO.Gap.Thin.Truth.Partial
