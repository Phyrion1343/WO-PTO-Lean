import OneYTruth.Gap.PartialTruth

/-!
# Testing a partial table in an arbitrary transitive domain

Even the local Tarski equations can be interpreted in any transitive
domain with the expected finite ordinals. The parse tree is explicit.
Thus the grow operation and the union of certified solutions need
no quantification over tables beyond that domain.
-/
namespace OmegaY.PTO.Gap.Thin.Parse.Passage
open Reduct Truth

variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  (B : Passage V T) {b d f n p v z : U} {m x y : W}

theorem arity_preimage (h : Arity T (B.e f) m) : ∃ n, B.e n = m := by
  obtain ⟨_,e⟩ := h
  exact (B.coords e).1

theorem good_down (h : Good T (B.e b) (B.e f)) : Good V b f := by
  obtain ⟨n,p,l,t⟩ := h
  have key : (∃ n', B.e n' = n) ∧ (∃ p', B.e p' = p) := by
    rcases t with ⟨q|q,_⟩|⟨q,_⟩|⟨q,_⟩|⟨q,_⟩ <;> exact B.payload q
  obtain ⟨⟨n,rfl⟩,⟨p,rfl⟩⟩ := key
  refine ⟨n,p,(B.finite _).mpr l,?_⟩
  rcases t with ⟨q,i,j,r,l,m⟩|⟨q,e,u⟩|⟨q,i,j,w,⟨mi,ai⟩,mj,aj⟩|⟨q,y,s,m,a⟩
  · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := B.coords r
    exact .inl ⟨q.imp (B.node _ _ _ _).mpr (B.node _ _ _ _).mpr,
      i,j,(B.pair _ _ _).mpr r,(B.mem _ _).mpr l,(B.mem _ _).mpr m⟩
  · exact .inr (.inl ⟨(B.node _ _ _ _).mpr q,(B.mem _ _).mpr e,(B.arity _ _).mpr u⟩)
  · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := B.coords w
    exact .inr (.inr (.inl ⟨(B.node _ _ _ _).mpr q,i,j,(B.pair _ _ _).mpr w,
      ⟨(B.mem _ _).mpr mi,(B.arity _ _).mpr ai⟩,(B.mem _ _).mpr mj,(B.arity _ _).mpr aj⟩))
  obtain ⟨y,rfl⟩ := B.arity_preimage a
  exact .inr (.inr (.inr ⟨(B.node _ _ _ _).mpr q,y,(B.succ _ _).mpr s,
    (B.mem _ _).mpr m,(B.arity _ _).mpr a⟩))

theorem tree (b : U) : Tree V b ↔ Tree T (B.e b) := by
  apply B.forall_mem
  intro f
  refine ⟨?_,B.good_down⟩
  rintro ⟨n,p,u,h⟩
  exact ⟨_,_,(B.finite _).mp u,B.shape_up h⟩

theorem validAt (d f v n : U) :
    ValidAt V d f v n ↔ ValidAt T (B.e d) (B.e f) (B.e v) (B.e n) :=
  and_congr (B.mem _ _) (and_congr (B.onDomain _ _) (B.arity _ _))

theorem valid_preimage (h : ValidAt T (B.e d) (B.e f) x y) :
    ∃ v n, B.e v = x ∧ B.e n = y ∧ ValidAt V d f v n := by
  obtain ⟨v,rfl⟩ := B.down _ _ h.1
  obtain ⟨n,rfl⟩ := B.arity_preimage h.2.2
  exact ⟨v,n,rfl,rfl,(B.validAt _ _ _ _).mpr h⟩

theorem part (G : HeadData T) (a d b t : U) :
    Truth.Part V a d b t ↔ Truth.Part T (B.e a) (B.e d) (B.e b) (B.e t) := by
  apply and_congr (B.tree _)
  constructor
  · rintro ⟨c,h⟩
    constructor
    · intro z m
      obtain ⟨z,rfl⟩ := B.down _ _ m
      obtain ⟨f,v,n,p,q,u⟩ := c _ ((B.mem _ _).mpr m)
      exact ⟨_,_,_,(B.pair _ _ _).mp p,(B.mem _ _).mp q,(B.validAt _ _ _ _).mp u⟩
    intro f v n m p
    obtain ⟨f,rfl⟩ := B.down _ _ m
    obtain ⟨v,n,rfl,rfl,u⟩ := B.valid_preimage p
    exact (B.entry _ _ _).symm.trans
      ((h _ _ _ ((B.mem _ _).mpr m) u).trans (B.eval G _ _ _ _ _ _))
  rintro ⟨c,h⟩
  constructor
  · intro z m
    obtain ⟨f,v,n,p,q,u⟩ := c _ ((B.mem _ _).mp m)
    obtain ⟨f,rfl⟩ := B.down _ _ q
    obtain ⟨v,n,rfl,rfl,w⟩ := B.valid_preimage u
    exact ⟨_,_,_,(B.pair _ _ _).mpr p,(B.mem _ _).mpr q,w⟩
  intro f v n m p
  exact (B.entry _ _ _).trans ((h _ _ _ ((B.mem _ _).mp m)
    ((B.validAt _ _ _ _).mp p)).trans (B.eval G _ _ _ _ _ _).symm)

theorem growth (G : HeadData T) (a d f t z : U) :
    (Mem V z t ∨ ∃ v n, Graph.Pair V z f v ∧ ValidAt V d f v n ∧ Eval V a d t f v n) ↔
    (Mem T (B.e z) (B.e t) ∨ ∃ v n, Graph.Pair T (B.e z) (B.e f) v ∧
      ValidAt T (B.e d) (B.e f) v n ∧ Eval T (B.e a) (B.e d) (B.e t) (B.e f) v n) := by
  apply or_congr (B.mem _ _)
  constructor
  · rintro ⟨v,n,p,q,u⟩
    exact ⟨_,_,(B.pair _ _ _).mp p,(B.validAt _ _ _ _).mp q,(B.eval G _ _ _ _ _ _).mp u⟩
  rintro ⟨v,n,p,q,u⟩
  obtain ⟨v,n,rfl,rfl,w⟩ := B.valid_preimage q
  exact ⟨_,_,(B.pair _ _ _).mpr p,w,(B.eval G _ _ _ _ _ _).mpr u⟩

#print axioms part
#print axioms growth
end OmegaY.PTO.Gap.Thin.Parse.Passage
