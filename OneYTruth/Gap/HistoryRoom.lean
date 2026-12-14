import OneYTruth.Gap.HistoryPlace

/-!
# Syntax certificates in levels below the head

A transitive search domain containing omega need not contain the
entire head. Room for two further Def steps above any two parameters
suffices to reconstruct every valid syntax certificate. Membership of
a node in the inner syntax class is a bounded test in the ambient
structure. Regularity therefore applies even to nonstandard parse trees.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {a d f n p v t s b i j x y z g : U}

namespace Levels.History

theorem Step.join (h : Step V a b) (l : Mem V x a) (r : Mem V y a) :
    ∃ z, Mem V z b ∧ ∀ u, Mem V u z ↔ Mem V u x ∨ Mem V u y := by
  have q : Matrix false (alt (bel 0 8) (bel 0 9)) :=
    .neg (.both (.neg (.mem _ _)) (.neg (.mem _ _)))
  obtain ⟨g,j,e⟩ := h.two ⟨x,l⟩ ⟨y,r⟩ q
  refine ⟨g,j,fun z => (e z).trans ?_⟩
  simp (disch := decide) only [EdgeCode.Sat,real_alt,Real,Truth.twoEnv,
    Truth.singletonEnv,update_self,update_of_ne,bel,inner]
  constructor
  · rintro ⟨w,rfl,t⟩
    exact t
  rintro (m|m)
  · exact ⟨⟨z,h.tr _ l _ m⟩,rfl,.inl m⟩
  exact ⟨⟨z,h.tr _ r _ m⟩,rfl,.inr m⟩

theorem Room.join (H : HeadData V) (h : Room V a) (l : Mem V x a) (r : Mem V y a) :
    ∃ z, Mem V z a ∧ ∀ u, Mem V u z ↔ Mem V u x ∨ Mem V u y := by
  obtain ⟨p,q,b,m,n,e,t,g⟩ := h _ _ l r
  obtain ⟨z,c,u⟩ := e.join m n
  exact ⟨z,g _ (t.sub H c),u⟩

end Levels.History

namespace Parse.Inside
variable (H : HeadData V) (tr : Head.Trans V a) (w : Mem V H.omega a) (room : Room V a)

def Read (V : ℕ → U → U → Prop) (a f : U) :=
  ∃ x n : Inside V a, x.val = f ∧ Well (inner V a) x n

theorem bad_nodes (H : HeadData V) (w : Mem V H.omega a) (d : U) :
    ∃ bad, ∀ f, Mem V f bad ↔ Mem V f d ∧ ¬Read V a f := by
  let σ := update (update (fun _ => H.omega) 13 a) 1 d
  obtain ⟨s,h⟩ := separate H _ (.neg Bound.syntax_small) Bound.syntax_fresh σ
  refine ⟨s,fun f => (h f).trans (and_congr Iff.rfl (not_congr ?_))⟩
  change (Mem V f a ∧ EdgeCode.Sat V (HeadTest.form Bound.candidate)
    (update σ 0 f)) ↔ Read V a f
  have eq (m : Mem V f a) :
      EdgeCode.Sat V (HeadTest.form Bound.candidate) (update σ 0 f) ↔
        ∃ n, Well (inner V a) ⟨f,m⟩ n := by
    let ρ : ℕ → Inside V a := update (fun _ => ⟨H.omega,w⟩) 0 ⟨f,m⟩
    have fit : ∀ j, update σ 0 f (HeadTest.slot j) = (ρ j).val := by
      intro j
      by_cases e : j = 0
      · subst j; simp [σ,ρ,HeadTest.slot]
      by_cases u : j = 1
      · subst j; simp [σ,ρ,HeadTest.slot]
      simp (disch := omega) only [σ,ρ,HeadTest.slot,if_neg e,if_neg u,update_of_ne]
    have g := form_inner (σ := ρ) (τ := update σ 0 f) (p := a) (q := Bound.candidate)
      (.exists' _ rfl (well_matrix _ _)) (by simp [σ]) fit
    simpa (disch := decide) only [EdgeCode.Sat,Bound.candidate,Real,well_real,ρ,
      update_self,update_of_ne] using g
  constructor
  · rintro ⟨m,e⟩
    obtain ⟨n,h⟩ := (eq m).mp e
    exact ⟨_,_,rfl,h⟩
  rintro ⟨x,n,rfl,h⟩
  exact ⟨x.property,(eq x.property).mpr ⟨n,h⟩⟩

variable {u r e m q : Inside V a}
include H room in
theorem close_inner (h : Tree (inner V a) e) (l : FiniteOrd (inner V a) m)
    (k : Shape (inner V a) e u m q) : Well (inner V a) u m := by
  obtain ⟨s,t,p⟩ := (room.closed H).add _ _ e.property u.property
  let b : Inside V a := ⟨s,t⟩
  have add (z : Inside V a) : Mem (inner V a) z b ↔ Mem (inner V a) z e ∨ z = u :=
    (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)
  have sub z (v : Mem (inner V a) z e) := (add _).mpr (.inl v)
  refine ⟨k.arity,b,(add _).mpr (.inr rfl),fun z v => ?_⟩
  rcases (add _).mp v with v|rfl
  · exact (h _ v).mono sub
  exact ⟨m,q,l,k.mono sub⟩

include H tr w room in
theorem leaf_inner (l : FiniteOrd (inner V a) m)
    (k : Node (inner V a) u m 0 q ∨ Node (inner V a) u m 1 q)
    (h : Leaf (inner V a) m q) : Well (inner V a) u m := by
  obtain ⟨z,b,o⟩ := H.least.1.1
  exact close_inner H room (e := ⟨z,tr _ w _ b⟩) (q := q)
    (fun x s => (o _ s).elim) l (.inl ⟨k,h⟩)

include H room in
theorem fork_inner (l : FiniteOrd (inner V a) m)
    (k : Node (inner V a) u m 3 q)
    (t : Graph.Pair (inner V a) q r e)
    (hx : Well (inner V a) r m) (hy : Well (inner V a) e m) :
    Well (inner V a) u m := by
  obtain ⟨b,s,u',c⟩ := hx
  obtain ⟨d,v,y',f⟩ := hy
  obtain ⟨g,j,z⟩ := room.join H s.property v.property
  let x : Inside V a := ⟨g,j⟩
  have left (h : Inside V a) (l : Mem (inner V a) h s) :
      Mem (inner V a) h x := (z _).mpr (.inl l)
  have right (h : Inside V a) (l : Mem (inner V a) h v) :
      Mem (inner V a) h x := (z _).mpr (.inr l)
  have ok (h : Inside V a) (p : Mem (inner V a) h x) : Good (inner V a) x h :=
    ((z h.val).mp p).elim (fun a => (c _ a).mono left) (fun a => (f _ a).mono right)
  exact close_inner H room ok l (q := q) (.inr (.inr (.inl
    ⟨k,r,e,t,⟨left _ u',b⟩,right _ y',d⟩)))


include H tr w in
theorem read_arity (r : Read V a f) (h : Arity V f m.val) :
    ∃ x : Inside V a, x.val = f ∧ Well (inner V a) x m := by
  obtain ⟨x,y,rfl,u⟩ := r
  obtain ⟨_,s⟩ := ((passage H tr w).arity x m).mpr h
  obtain ⟨_,t⟩ := u.1
  obtain rfl := s.fst t
  exact ⟨x,rfl,u⟩

include H tr w room

theorem read_pair (v : Graph.Pair V p r.val e.val) :
    ∃ z : Inside V a, z.val = p ∧ Graph.Pair (inner V a) z r e := by
  obtain ⟨z,t,u⟩ := (room.closed H).pair _ _ r.property e.property
  exact ⟨⟨z,t⟩,Val.Bounded.pair_unique H u v,((passage H tr w).pair _ _ _).mpr u⟩

theorem read_node {k : ℕ} (h : Node V f m.val k q.val) :
    ∃ z : Inside V a, z.val = f ∧ Node (inner V a) z m k q := by
  obtain ⟨t,c,r,s,num⟩ := h
  obtain ⟨y,d,l⟩ := Check.in_omega H k
  obtain rfl := Check.unique H _ num d
  let b : Inside V a := ⟨c,tr _ w _ ((H.numbers _).mp l)⟩
  obtain ⟨u,rfl,p⟩ := read_pair H tr w room (r := b) (e := q) s
  obtain ⟨x,e,t⟩ := read_pair H tr w room (r := m) (e := u) r
  exact ⟨x,e,u,b,t,p,((passage H tr w).numeral _ _).mpr num⟩

theorem leaf_read (l : FiniteOrd (inner V a) m)
    (k : Node V f m.val 0 p ∨ Node V f m.val 1 p) (h : Leaf V m.val p) :
    Read V a f := by
  obtain ⟨i,j,q,mi,mj⟩ := h
  let u : Inside V a := ⟨i,tr _ m.property _ mi⟩
  let v : Inside V a := ⟨j,tr _ m.property _ mj⟩
  obtain ⟨b,rfl,r⟩ := read_pair H tr w room (r := u) (e := v) q
  have leaf : Leaf (inner V a) m b := ⟨u,v,r,mi,mj⟩
  rcases k with k|k
  · obtain ⟨x,e,v⟩ := read_node H tr w room k
    exact ⟨x,m,e,leaf_inner H tr w room l (.inl v) leaf⟩
  obtain ⟨x,e,v⟩ := read_node H tr w room k
  exact ⟨x,m,e,leaf_inner H tr w room l (.inr v) leaf⟩

theorem climb (g : Good V d f)
    (four : ∀ u, Mem V u d → Parse.Descent.Path V 4 f u → Read V a u)
    (six : ∀ u, Mem V u d → Parse.Descent.Path V 6 f u → Read V a u) :
    Read V a f := by
  obtain ⟨n,p,l,k⟩ := g
  let b : Inside V a := ⟨n,tr _ w _ (l _ H.least.1)⟩
  have num := (finite_iff H tr w b).mpr l
  rcases k with ⟨k,h⟩|⟨k,m,r⟩|⟨k,i,j,q,⟨mi,ai⟩,mj,aj⟩|⟨k,n,s,m,r⟩
  · exact leaf_read H tr w room num k h
  · obtain ⟨u,rfl,h,ds,e,t⟩ := read_arity H tr w (m := b)
      (four _ m (k.down (i := 0) rfl)) r
    obtain ⟨x,l,v⟩ := read_node H tr w room (m := b) k
    exact ⟨x,b,l,close_inner H room t num (q := u) (.inr (.inl ⟨v,e,h⟩))⟩
  · obtain ⟨i,rfl,hi⟩ := read_arity H tr w (m := b) (six _ mi (k.down (i := 2)
      (Parse.Descent.below (k := 0) q (.inl rfl) rfl))) ai
    obtain ⟨j,rfl,hj⟩ := read_arity H tr w (m := b) (six _ mj (k.down (i := 2)
      (Parse.Descent.below (k := 0) q (.inr rfl) rfl))) aj
    obtain ⟨u,rfl,v⟩ := read_pair H tr w room q
    obtain ⟨x,l,w'⟩ := read_node H tr w room (m := b) k
    exact ⟨x,b,l,fork_inner H room num w' v hi hj⟩
  · obtain ⟨u,y,rfl,t⟩ := four _ m (k.down (i := 0) rfl)
    obtain ⟨_,g⟩ := ((passage H tr w).arity u y).mp t.1
    obtain ⟨_,v⟩ := r
    obtain rfl := g.fst v
    obtain ⟨x,l,c⟩ := read_node H tr w room (m := b) k
    obtain ⟨h,ds,e,z⟩ := t
    exact ⟨x,b,l,close_inner H room z num (q := u)
      (.inr (.inr (.inr ⟨c,y,((passage H tr w).succ _ _).mpr s,e,h⟩)))⟩

theorem room_syntax : Syntax V a := by
  intro f n h
  obtain ⟨⟨x,p⟩,d,m,t⟩ := h
  obtain ⟨bad,sep⟩ := bad_nodes H w d
  have read : Read V a f := by
    by_contra no
    apply Parse.Descent.no_descent H bad ⟨f,(sep _).mpr ⟨m,no⟩⟩
    intro z l
    obtain ⟨q,k⟩ := (sep _).mp l
    by_contra fail
    apply k
    apply climb H tr w room (t _ q)
    · intro u m p
      exact Classical.byContradiction fun b => fail (.inl ⟨u,(sep _).mpr ⟨m,b⟩,p⟩)
    intro u m p
    exact Classical.byContradiction fun b => fail (.inr ⟨u,(sep _).mpr ⟨m,b⟩,p⟩)
  obtain ⟨x,y,rfl,t⟩ := read
  obtain ⟨_,s⟩ := ((passage H tr w).arity _ _).mp t.1
  exact ⟨x,y,rfl,p.fst s,t⟩

#print axioms room_syntax
end Parse.Inside
end OmegaY.PTO.Gap.Thin
