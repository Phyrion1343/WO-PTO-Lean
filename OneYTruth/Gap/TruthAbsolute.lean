import OneYTruth.Gap.ParseAbsolute

/-!
# Satisfaction rows in transitive substructures

The larger model may quantify over additional sets. Every valid
assignment belongs to the valuation domain and every syntax code
has a preimage. The rows therefore obey the same Tarski clauses in
both structures. This result compares given tables and does not
assume uniqueness of external solutions to the internal recursion.
-/
namespace OmegaY.PTO.Gap.Thin
open Reduct
variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}

namespace Parse.Passage
variable (B : Passage V T)

theorem onDomain (f n : U) :
    Graph.OnDomain V f n ↔ Graph.OnDomain T (B.e f) (B.e n) := by
  constructor
  · rintro ⟨c,d⟩
    constructor
    · intro z m
      obtain ⟨z,rfl⟩ := B.down _ _ m
      obtain ⟨x,y,a,b⟩ := c z ((B.mem _ _).mpr m)
      exact ⟨_,_,(B.mem _ _).mp a,(B.pair _ _ _).mp b⟩
    intro x m
    obtain ⟨x,rfl⟩ := B.down _ _ m
    obtain ⟨y,a,u⟩ := d x ((B.mem _ _).mpr m)
    refine ⟨_,(B.entry _ _ _).mp a,?_⟩
    intro z e
    obtain ⟨z,rfl⟩ := (B.entry_coords e).2
    exact congrArg B.e (u z ((B.entry _ _ _).mpr e))
  · rintro ⟨c,d⟩
    constructor
    · intro z m
      obtain ⟨x,y,a,b⟩ := c _ ((B.mem _ _).mp m)
      obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := B.coords b
      exact ⟨_,_,(B.mem _ _).mpr a,(B.pair _ _ _).mpr b⟩
    intro x m
    obtain ⟨y,a,u⟩ := d _ ((B.mem _ _).mp m)
    obtain ⟨y,rfl⟩ := (B.entry_coords a).2
    exact ⟨_,(B.entry _ _ _).mpr a,
      fun z e => B.e.injective (u _ ((B.entry _ _ _).mp e))⟩

theorem atom (b : Bool) (p v : U) : Truth.Atom V b p v ↔ Truth.Atom T b (B.e p) (B.e v) := by
  have test (x y : U) : (if b then Mem V x y else x = y) ↔
      (if b then Mem T (B.e x) (B.e y) else B.e x = B.e y) := by
    cases b
    · exact B.e.injective.eq_iff.symm
    exact B.mem x y
  constructor
  · rintro ⟨i,j,x,y,h,u,w,l⟩
    exact ⟨_,_,_,_,(B.pair _ _ _).mp h,(B.entry _ _ _).mp u,(B.entry _ _ _).mp w,
      (test _ _).mp l⟩
  · rintro ⟨i,j,x,y,h,u,w,l⟩
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := B.coords h
    obtain ⟨x,rfl⟩ := (B.entry_coords u).2
    obtain ⟨y,rfl⟩ := (B.entry_coords w).2
    exact ⟨_,_,_,_,(B.pair _ _ _).mpr h,(B.entry _ _ _).mpr u,(B.entry _ _ _).mpr w,
      (test _ _).mpr l⟩

theorem conj (t p v : U) : Truth.Conj V t p v ↔ Truth.Conj T (B.e t) (B.e p) (B.e v) := by
  constructor
  · rintro ⟨i,j,h,u,w⟩
    exact ⟨_,_,(B.pair _ _ _).mp h,(B.entry _ _ _).mp u,(B.entry _ _ _).mp w⟩
  · rintro ⟨i,j,h,u,w⟩
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := B.coords h
    exact ⟨_,_,(B.pair _ _ _).mpr h,(B.entry _ _ _).mpr u,(B.entry _ _ _).mpr w⟩

/-- The pair witness in Append is essential for lifting the biconditional
about all objects of the larger model. -/
theorem append (G : HeadData T) (g v x : U) :
    Val.Append V v x g ↔ Val.Append T (B.e v) (B.e x) (B.e g) := by
  constructor
  · rintro ⟨n,h,d,⟨z,m,p⟩,all⟩
    refine ⟨_,(B.finite _).mp h,(B.onDomain _ _).mp d,
      ⟨_,(B.mem _ _).mp m,(B.pair _ _ _).mp p⟩,?_⟩
    intro u
    constructor
    · intro a
      obtain ⟨u,rfl⟩ := B.down _ _ a
      exact ((all u).mp ((B.mem _ _).mpr a)).imp (B.mem _ _).mp (B.pair _ _ _).mp
    · rintro (l|q)
      · obtain ⟨u,rfl⟩ := B.down _ _ l
        exact (B.mem _ _).mp ((all _).mpr (.inl ((B.mem _ _).mpr l)))
      have e := Val.Bounded.pair_unique G ((B.pair _ _ _).mp p) q
      exact e ▸ (B.mem _ _).mp m
  · rintro ⟨n,h,d,⟨z,m,p⟩,all⟩
    obtain ⟨z,rfl⟩ := B.down _ _ m
    obtain ⟨n,rfl⟩ := (B.coords p).1
    exact ⟨_,(B.finite _).mpr h,(B.onDomain _ _).mpr d,
      ⟨_,(B.mem _ _).mpr m,(B.pair _ _ _).mpr p⟩,
      fun u => (B.mem _ _).trans ((all _).trans
        (or_congr (B.mem _ _).symm (B.pair _ _ _).symm))⟩

theorem someValue (G : HeadData T) (a d t p v : U) :
    Truth.SomeValue V a d t p v ↔ Truth.SomeValue T (B.e a) (B.e d) (B.e t) (B.e p) (B.e v) := by
  constructor
  · rintro ⟨x,u,l,b,q,g⟩
    exact ⟨_,_,(B.mem _ _).mp l,(B.mem _ _).mp b,(B.append G _ _ _).mp q,(B.entry _ _ _).mp g⟩
  · rintro ⟨x,u,l,b,q,g⟩
    obtain ⟨x,rfl⟩ := B.down _ _ l
    obtain ⟨u,rfl⟩ := B.down _ _ b
    exact ⟨_,_,(B.mem _ _).mpr l,(B.mem _ _).mpr b,(B.append G _ _ _).mpr q,
      (B.entry _ _ _).mpr g⟩

theorem eval (G : HeadData T) (a d t f v n : U) :
    Truth.Eval V a d t f v n ↔
    Truth.Eval T (B.e a) (B.e d) (B.e t) (B.e f) (B.e v) (B.e n) := by
  unfold Truth.Eval
  simp only [B.node,B.atom,B.entry,B.conj,B.someValue G]
  constructor
  · rintro ⟨p,k⟩
    exact ⟨_,k⟩
  · rintro ⟨p,k⟩
    have l : ∃ z, B.e z = p := by
      rcases k with ⟨b,_⟩|⟨b,_⟩|⟨b,_⟩|⟨b,_⟩|⟨b,_⟩ <;> exact (B.payload b).2
    obtain ⟨z,rfl⟩ := l
    exact ⟨z,k⟩

end Parse.Passage

namespace Truth
variable (H : HeadData V) (G : HeadData T) (e : U ↪ W)
    (mem : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))
    (down : ∀ y z, Mem T z (e y) → ∃ x, e x = z)
    (w : e H.omega = G.omega)

include H G mem down w

theorem admissible_absolute (d f v n : U) :
    Admissible V d f v n ↔ Admissible T (e d) (e f) (e v) (e n) :=
  and_congr (mem _ _) (and_congr ((Parse.Bound.passage H G e mem down w).onDomain _ _)
    (Parse.well_absolute H G e mem down w f n))

theorem admissible_preimage {d : U} {f v n : W} (h : Admissible T (e d) f v n) :
    ∃ x y z, e x = f ∧ e y = v ∧ e z = n ∧ Admissible V d x y z := by
  obtain ⟨y,rfl⟩ := down d v h.1
  obtain ⟨x,z,rfl,rfl,_⟩ := Parse.well_preimage H G e mem down w h.2.2
  exact ⟨x,y,z,rfl,rfl,rfl,(admissible_absolute H G e mem down w _ _ _ _).mpr h⟩

theorem row_absolute (a d t : U) :
    RowTest V a d t ↔ RowTest T (e a) (e d) (e t) := by
  let B := Parse.Bound.passage H G e mem down w
  have adm := admissible_absolute H G e mem down w
  have pre := @admissible_preimage U W V T H G e mem down w
  have dom := Val.domain_absolute H G e mem down w a d
  constructor
  · rintro ⟨l,c,r⟩
    refine ⟨dom.mp l,?_,?_⟩
    · intro z m
      obtain ⟨z,rfl⟩ := down _ _ m
      obtain ⟨f,v,n,p,b⟩ := c _ ((mem _ _).mpr m)
      exact ⟨_,_,_,(B.pair _ _ _).mp p,(adm _ _ _ _).mp b⟩
    intro f v n h
    obtain ⟨f,v,n,rfl,rfl,rfl,b⟩ := pre h
    exact (B.entry _ _ _).symm.trans ((r _ _ _ b).trans (B.eval G _ _ _ _ _ _))
  · rintro ⟨l,c,r⟩
    refine ⟨dom.mpr l,?_,?_⟩
    · intro z m
      obtain ⟨f,v,n,p,b⟩ := c _ ((mem _ _).mp m)
      obtain ⟨f,v,n,rfl,rfl,rfl,h⟩ := pre b
      exact ⟨_,_,_,(B.pair _ _ _).mpr p,h⟩
    intro f v n h
    exact (B.entry _ _ _).trans ((r _ _ _ ((adm _ _ _ _).mp h)).trans
      (B.eval G _ _ _ _ _ _).symm)

#print axioms Parse.Passage.onDomain
#print axioms Parse.Passage.append
#print axioms Parse.Passage.eval
#print axioms admissible_preimage
#print axioms row_absolute

end Truth
end OmegaY.PTO.Gap.Thin
