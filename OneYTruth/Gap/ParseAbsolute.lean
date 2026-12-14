import OneYTruth.Gap.ValAbsolute

/-!
# Internal parse trees and transitive substructures

A proof of well-formedness is a set of nodes. A direct child of a node
is four or six membership steps below it in the Kuratowski encoding.
A nonempty set of nodes, each having another such node below it, would
contradict set regularity after adjoining the intermediate objects.

For a transitive embedding with common natural numbers we use the image
of the smaller head as a bound for the syntax test. Separation inside
an arbitrary certificate collects failures of this test. Each failure
forces a failure at a direct child. Thus every well-formed formula has
a certificate already in that head, even for nonstandard syntax.
-/
namespace OmegaY.PTO.Gap.Thin.Parse
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop}

namespace Descent
variable {x y z b : U} {k : ℕ}

def Path (V : ℕ → U → U → Prop) : ℕ → U → U → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ t, Mem V t x ∧ Path V n t y

def landing (V : ℕ → U → U → Prop) (b : U) (k : ℕ) (x : U) :=
  ∃ y, Mem V y b ∧ Path V k x y

theorem step {n : ℕ} :
    landing V b (n+1) x ↔ ∃ y, Mem V y x ∧ landing V b n y := by
  constructor
  · rintro ⟨y,m,z,h,p⟩
    exact ⟨z,h,y,m,p⟩
  rintro ⟨z,h,y,m,p⟩
  exact ⟨y,m,z,h,p⟩

def test : ℕ → ℕ → Formula
  | 0, x => bel x 8
  | n+1, x => bounded (x+9) x (test n (x+9))

theorem small (k x) : Matrix true (test k x) := by
  induction k generalizing x with
  | zero => exact .mem _ _
  | succ n ih => exact .bd _ _ (by omega) (ih _)

theorem fresh (k x) (h : x ≠ 2) : ¬(test k x).free false 2 := by
  induction k generalizing x with
  | zero => simp [test,bel,free,Ne.symm h]
  | succ n ih => simp [test,bounded,free,bel,ih (x+9) (by omega),Ne.symm h]

theorem test_real (k x) :
    (test k x).Real V D σ ζ ↔ landing V (σ 8) k (σ x) := by
  induction k generalizing σ x with
  | zero => simp [test,Real,bel,Mem,landing,Path]
  | succ n ih =>
    rw [step]
    simp (disch := omega) only [test,bounded,bel,Real,ih,Mem,update_self,update_of_ne]

theorem union_obj (h : Valid V (fun _ => True) unionAx) (s : U) :
    ∃ u, ∀ z, Mem V z u ↔ ∃ y, Mem V y s ∧ Mem V z y := by
  have q := h (fun _ => s) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,
    Mem,update_self,update_of_ne] using q

theorem join_obj (h : Valid V (fun _ => True) unionAx)
    (p : Valid V (fun _ => True) pairAx) (a b : U) :
    ∃ c, ∀ z, Mem V z c ↔ Mem V z a ∨ Mem V z b := by
  have q := p (update (fun _ => a) 1 b) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [pairAx,Real,real_all,real_iffF,real_alt,bel,
    update_self,update_of_ne] at q
  obtain ⟨s,e⟩ := q
  obtain ⟨c,u⟩ := union_obj h s
  refine ⟨c,fun z => (u z).trans ?_⟩
  constructor
  · rintro ⟨y,t,m⟩
    rcases (e _).mp t with rfl|rfl
    · exact .inl m
    · exact .inr m
  exact fun d => d.elim (fun m => ⟨a,(e _).mpr (.inl rfl),m⟩)
    (fun m => ⟨b,(e _).mpr (.inr rfl),m⟩)

/-- The first argument is the parent pool. Adjoin only objects on
short paths with a landing in the prescribed set b. -/
theorem intermediates (H : HeadData V) (s b : U) (k : ℕ) :
    ∃ t, (∀ x, Mem V x s → landing V b (k+1) x →
      ∃ y, Mem V y x ∧ (Mem V y t ∨ Mem V y b)) ∧
      ∀ x, Mem V x t → ∃ y, Mem V y x ∧ (Mem V y t ∨ Mem V y b) := by
  induction k generalizing s with
  | zero =>
    obtain ⟨a,_,e⟩ := H.least.1.1
    refine ⟨a,?_,fun x m => (e x m).elim⟩
    intro x _ h
    obtain ⟨y,m,z,l,p⟩ := step.mp h
    exact ⟨y,m,.inr ((show y = z from p).symm ▸ l)⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := union_obj (H.base _ .union) s
    obtain ⟨t,up,down⟩ := ih u
    let ρ := update (fun _ : ℕ => u) 8 b
    obtain ⟨c,hc⟩ := separate H _ (small (n+1) 0) (fresh _ _ (by decide)) ρ
    simp (disch := decide) only [test_real,ρ,update_self,update_of_ne] at hc
    obtain ⟨r,hr⟩ := join_obj (H.base _ .union) (H.base _ .pair) t c
    refine ⟨r,?_,?_⟩
    · intro x m l
      obtain ⟨y,v,q⟩ := step.mp l
      exact ⟨y,v,.inl ((hr y).mpr (.inr ((hc y).mpr ⟨(hu y).mpr ⟨x,m,v⟩,q⟩)))⟩
    · intro x m
      have h : ∃ y, Mem V y x ∧ (Mem V y t ∨ Mem V y b) := by
        rcases (hr _).mp m with h|h
        · exact down _ h
        exact up x ((hc x).mp h).1 ((hc x).mp h).2
      obtain ⟨y,l,e⟩ := h
      exact ⟨y,l,e.imp (fun r => (hr _).mpr (.inl r)) id⟩

theorem no_descent (H : HeadData V) (b : U) (non : ∃ x, Mem V x b)
    (go : ∀ x, Mem V x b → landing V b 4 x ∨ landing V b 6 x) : False := by
  obtain ⟨p,lp,rp⟩ := intermediates H b b 3
  obtain ⟨q,lq,rq⟩ := intermediates H b b 5
  obtain ⟨u,hu⟩ := join_obj (H.base _ .union) (H.base _ .pair) p q
  obtain ⟨a,ha⟩ := join_obj (H.base _ .union) (H.base _ .pair) u b
  obtain ⟨w,mw⟩ := non
  obtain ⟨v,m,s⟩ := regular H a ⟨w,(ha _).mpr (.inr mw)⟩
  have l : ¬ ∃ y, Mem V y v ∧ (Mem V y p ∨ Mem V y b) := by
    rintro ⟨y,t,c⟩
    exact s y t ((ha _).mpr (c.imp (fun h => (hu _).mpr (.inl h)) id))
  have r : ¬ ∃ y, Mem V y v ∧ (Mem V y q ∨ Mem V y b) := by
    rintro ⟨y,t,c⟩
    exact s y t ((ha _).mpr (c.imp (fun h => (hu _).mpr (.inr h)) id))
  rcases (ha _).mp m with h|h
  · exact ((hu _).mp h).elim (fun d => l (rp _ d)) (fun d => r (rq _ d))
  exact (go v h).elim (fun d => l (lp v h d)) (fun d => r (lq v h d))

theorem below {q t u : U} (p : Graph.Pair V x q t) (e : y = q ∨ y = t)
    (h : Path V k y u) : Path V (k+2) x u := by
  obtain ⟨m,a,b⟩ := p.coords.mpr e
  exact ⟨m,a,y,b,h⟩

end Descent

/-- A transitive embedding with the same finite ordinals on its domain. -/
structure Passage (V : ℕ → U → U → Prop) (T : ℕ → W → W → Prop) where
  e : U ↪ W
  mem : ∀ x y, Mem V x y ↔ Mem T (e x) (e y)
  down : ∀ y z, Mem T z (e y) → ∃ x, e x = z
  finite : ∀ n, FiniteOrd V n ↔ FiniteOrd T (e n)

namespace Passage

variable (B : Passage V T) {x y z d f n p : U} {i j u : W}

theorem pair (z x y : U) :
    Graph.Pair V z x y ↔ Graph.Pair T (B.e z) (B.e x) (B.e y) := by
  let ρ : ℕ → U := update (update (fun _ => z) 8 x) 9 y
  have m := Val.Bounded.ordered_small (z := 0) (x := 8) (y := 9) (.inl rfl)
  have b := m.absolute (V := V) (T := T) (D := fun _ => True)
    (E := fun _ => True) (ζ := fun _ _ => False) (θ := fun _ _ => False)
    (σ := ρ) (ρ := B.e ∘ ρ) B.e B.mem B.down (fun _ => rfl)
  simpa (disch := first | (unfold Delta.Clean; omega) | decide) only
    [Val.Bounded.ordered_real,comp_apply,ρ,update_self,update_of_ne] using b

theorem coords (m : Graph.Pair T (B.e z) i j) :
    (∃ a, B.e a = i) ∧ (∃ b, B.e b = j) := by
  have h (q : W) (l : q = i ∨ q = j) : ∃ t, B.e t = q := by
    obtain ⟨w,m',d⟩ := m.coords.mpr l
    obtain ⟨s,rfl⟩ := B.down z w m'
    exact B.down s q d
  exact ⟨h i (.inl rfl),h j (.inr rfl)⟩

theorem entry (f x y : U) :
    Graph.Entry V f x y ↔ Graph.Entry T (B.e f) (B.e x) (B.e y) := by
  constructor
  · rintro ⟨z,m,h⟩
    exact ⟨_,(B.mem _ _).mp m,(B.pair _ _ _).mp h⟩
  · rintro ⟨z,m,h⟩
    obtain ⟨z,rfl⟩ := B.down f _ m
    exact ⟨_,(B.mem _ _).mpr m,(B.pair _ _ _).mpr h⟩

theorem entry_coords (m : Graph.Entry T (B.e f) i j) :
    (∃ a, B.e a = i) ∧ (∃ b, B.e b = j) := by
  obtain ⟨z,h,a⟩ := m
  obtain ⟨z,rfl⟩ := B.down f z h
  exact B.coords a

theorem succ (x y : U) : Check.Succ V x y ↔ Check.Succ T (B.e x) (B.e y) := by
  constructor
  · intro h u
    constructor
    · intro m
      obtain ⟨z,rfl⟩ := B.down _ _ m
      exact ((h _).mp ((B.mem _ _).mpr m)).imp (B.mem _ _).mp (congrArg B.e)
    · rintro (m|rfl)
      · obtain ⟨z,rfl⟩ := B.down _ _ m
        exact (B.mem _ _).mp ((h _).mpr (.inl ((B.mem _ _).mpr m)))
      exact (B.mem _ _).mp ((h _).mpr (.inr rfl))
  · intro h z
    exact (B.mem _ _).trans ((h _).trans (or_congr (B.mem _ _).symm B.e.injective.eq_iff))

theorem numeral (k : ℕ) (x : U) : Check.NatAt V k x ↔ Check.NatAt T k (B.e x) := by
  induction k generalizing x with
  | zero =>
    constructor
    · intro h u m
      obtain ⟨t,rfl⟩ := B.down x u m
      exact h _ ((B.mem _ _).mpr m)
    exact fun h t m => h _ ((B.mem _ _).mp m)
  | succ k ih =>
    constructor
    · rintro ⟨z,q,s⟩
      exact ⟨_,(ih z).mp q,(B.succ _ _).mp s⟩
    · rintro ⟨z,q,s⟩
      obtain ⟨u,rfl⟩ := B.down x z ((s _).mpr (.inr rfl))
      exact ⟨_,(ih u).mpr q,(B.succ _ _).mpr s⟩

theorem arity (f n : U) : Arity V f n ↔ Arity T (B.e f) (B.e n) := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,(B.pair _ _ _).mp h⟩
  · rintro ⟨b,h⟩
    obtain ⟨x,rfl⟩ := (B.coords h).2
    exact ⟨_,(B.pair _ _ _).mpr h⟩

theorem node (f n : U) (t : ℕ) (p : U) :
    Node V f n t p ↔ Node T (B.e f) (B.e n) t (B.e p) := by
  constructor
  · rintro ⟨b,c,h,k,u⟩
    exact ⟨_,_,(B.pair _ _ _).mp h,(B.pair _ _ _).mp k,(B.numeral _ _).mp u⟩
  · rintro ⟨b,c,h,k,u⟩
    obtain ⟨b,rfl⟩ := (B.coords h).2
    obtain ⟨c,rfl⟩ := (B.coords k).1
    exact ⟨_,_,(B.pair _ _ _).mpr h,(B.pair _ _ _).mpr k,(B.numeral _ _).mpr u⟩

theorem payload {k : ℕ} (h : Node T (B.e f) i k j) :
    (∃ n, B.e n = i) ∧ (∃ p, B.e p = j) := by
  obtain ⟨b,t,a,r,_⟩ := h
  obtain ⟨x,rfl⟩ := (B.coords a).2
  exact ⟨(B.coords a).1,(B.coords r).2⟩

theorem child (d n f : U) : Child V d n f → Child T (B.e d) (B.e n) (B.e f) :=
  fun h => ⟨(B.mem _ _).mp h.1,(B.arity _ _).mp h.2⟩

theorem shape_up (h : Shape V d f n p) : Shape T (B.e d) (B.e f) (B.e n) (B.e p) := by
  rcases h with ⟨a,i,j,r,l,m⟩|⟨a,c⟩|⟨a,x,y,l,u,t⟩|⟨a,w,s,z⟩
  · exact .inl ⟨a.imp (B.node _ _ _ _).mp (B.node _ _ _ _).mp,
      _,_,(B.pair _ _ _).mp r,(B.mem _ _).mp l,(B.mem _ _).mp m⟩
  · exact .inr (.inl ⟨(B.node _ _ _ _).mp a,B.child _ _ _ c⟩)
  · exact .inr (.inr (.inl ⟨(B.node _ _ _ _).mp a,_,_,(B.pair _ _ _).mp l,
      B.child _ _ _ u,B.child _ _ _ t⟩))
  exact .inr (.inr (.inr ⟨(B.node _ _ _ _).mp a,_,(B.succ _ _).mp s,B.child _ _ _ z⟩))

theorem well_up (h : Well V f n) : Well T (B.e f) (B.e n) := by
  obtain ⟨r,d,m,g⟩ := h
  refine ⟨(B.arity _ _).mp r,_,(B.mem _ _).mp m,?_⟩
  intro x hx
  obtain ⟨u,rfl⟩ := B.down _ _ hx
  obtain ⟨i,y,q,t⟩ := g u ((B.mem _ _).mpr hx)
  exact ⟨_,_,(B.finite _).mp q,B.shape_up t⟩

end Passage

section Closure
variable {f n d d' p x y : U}

def Tree (V : ℕ → U → U → Prop) (d : U) := ∀ t, Mem V t d → Good V d t

theorem Shape.mono (h : Shape V d f n p) (sub : ∀ t, Mem V t d → Mem V t d') :
    Shape V d' f n p := by
  have ch {a b : U} (c : Child V d a b) : Child V d' a b := ⟨sub b c.1,c.2⟩
  rcases h with h|⟨a,c⟩|⟨a,i,j,l,u,t⟩|⟨a,w,s,z⟩
  · exact .inl h
  · exact .inr (.inl ⟨a,ch c⟩)
  · exact .inr (.inr (.inl ⟨a,i,j,l,ch u,ch t⟩))
  exact .inr (.inr (.inr ⟨a,w,s,ch z⟩))

theorem Good.mono (h : Good V d f) (sub : ∀ t, Mem V t d → Mem V t d') :
    Good V d' f := by
  obtain ⟨i,u,b,s⟩ := h
  exact ⟨i,u,b,s.mono sub⟩

variable (M : Head.Model V)
include M

theorem close (h : Tree V d) (l : FiniteOrd V n) (k : Shape V d f n p) :
    Well V f n := by
  obtain ⟨s,a⟩ := Image.double M f f
  obtain ⟨c,b⟩ := Descent.join_obj M.union M.pair d s
  have sub (t) (m : Mem V t d) := (b t).mpr (.inl m)
  refine ⟨k.arity,c,(b _).mpr (.inr ((a _).mpr (.inl rfl))),fun u m => ?_⟩
  rcases (b u).mp m with r|r
  · exact (h u r).mono sub
  obtain rfl := ((a u).mp r).elim id id
  exact ⟨n,p,l,k.mono sub⟩

theorem leaf_close (l : FiniteOrd V n) (k : Node V f n 0 p ∨ Node V f n 1 p)
    (h : Leaf V n p) : Well V f n := by
  have q := M.empty (fun _ => f) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne] at q
  obtain ⟨s,e⟩ := q
  exact close M (d := s) (fun i m => (e i m).elim) l (p := p) (.inl ⟨k,h⟩)

theorem fork_close (l : FiniteOrd V n) (k : Node V f n 3 p) (q : Graph.Pair V p x y)
    (hx : Well V x n) (hy : Well V y n) : Well V f n := by
  obtain ⟨a,s,u,b⟩ := hx
  obtain ⟨c,t,v,g⟩ := hy
  obtain ⟨d,e⟩ := Descent.join_obj M.union M.pair s t
  have ls (z) (m : Mem V z s) := (e z).mpr (.inl m)
  have rs (z) (m : Mem V z t) := (e z).mpr (.inr m)
  have ok (z) (m : Mem V z d) : Good V d z :=
    ((e z).mp m).elim (fun r => (b _ r).mono ls) (fun r => (g _ r).mono rs)
  exact close M ok l (p := p) (.inr (.inr (.inl ⟨k,x,y,q,⟨ls x u,a⟩,rs y v,c⟩)))

end Closure

/-- Source and target share the finite objects. Only the source must be
able to combine existing certificates in a single set. -/
structure Origin (V : ℕ → U → U → Prop) (T : ℕ → W → W → Prop) extends Passage V T where
  source : Head.Model V
  target : HeadData T
  numbers : ∀ y, Mem T y target.omega → ∃ n, e n = y

namespace Origin
open _root_.OmegaY.PTO.Gap.Thin.Parse.Descent
variable (B : Origin V T) {f n p i j z : W} {d : W}

def Read (f : W) := ∃ x y, B.e x = f ∧ Well V x y

theorem read_arity (r : B.Read f) {a : U} (h : Arity T f (B.e a)) :
    ∃ x, B.e x = f ∧ Well V x a := by
  obtain ⟨x,y,rfl,u⟩ := r
  obtain ⟨_,s⟩ := (B.arity x a).mpr h
  obtain ⟨_,t⟩ := u.1
  obtain rfl := s.fst t
  exact ⟨x,rfl,u⟩

theorem read_pair {a b : U} (q : Graph.Pair T p (B.e a) (B.e b)) :
    ∃ u, B.e u = p ∧ Graph.Pair V u a b := by
  obtain ⟨u,t⟩ := Image.pair B.source a b
  exact ⟨u,Val.Bounded.pair_unique B.target ((B.pair _ _ _).mp t) q,t⟩

theorem read_node {a b : U} {k : ℕ} (q : Node T f (B.e a) k (B.e b)) :
    ∃ x, B.e x = f ∧ Node V x a k b := by
  obtain ⟨t,c,r,s,num⟩ := q
  obtain ⟨h,rfl⟩ := B.numbers c ((B.target.numbers _).mp
    (by obtain ⟨u,z,l⟩ := Check.in_omega B.target k
        exact Check.unique B.target _ z num ▸ l))
  obtain ⟨u,rfl,q⟩ := B.read_pair s
  obtain ⟨x,e,t⟩ := B.read_pair r
  exact ⟨x,e,u,h,t,q,(B.numeral _ _).mpr num⟩

theorem leaf_read {a : U} (l : FiniteOrd V a)
    (k : Node T f (B.e a) 0 p ∨ Node T f (B.e a) 1 p) (h : Leaf T (B.e a) p) :
    B.Read f := by
  obtain ⟨i,j,q,mi,mj⟩ := h
  obtain ⟨i,rfl⟩ := B.down _ _ mi
  obtain ⟨j,rfl⟩ := B.down _ _ mj
  obtain ⟨u,rfl,r⟩ := B.read_pair q
  have leaf : Leaf V a u := ⟨_,_,r,(B.mem _ _).mpr mi,(B.mem _ _).mpr mj⟩
  rcases k with k|k
  · obtain ⟨x,e,v⟩ := B.read_node k
    exact ⟨x,a,e,leaf_close B.source l (.inl v) leaf⟩
  obtain ⟨x,e,v⟩ := B.read_node k
  exact ⟨x,a,e,leaf_close B.source l (.inr v) leaf⟩

theorem climb (g : Good T d f)
    (four : ∀ u, Mem T u d → Descent.Path T 4 f u → B.Read u)
    (six : ∀ u, Mem T u d → Descent.Path T 6 f u → B.Read u) :
    B.Read f := by
  obtain ⟨n,p,l,k⟩ := g
  obtain ⟨a,rfl⟩ := B.numbers _ (l _ B.target.least.1)
  have num := (B.finite _).mpr l
  have path {t : ℕ} (e : Node T f (B.e a) t p) {u : W} {k : ℕ}
      (h : Descent.Path T k p u) : Descent.Path T (k+4) f u := by
    obtain ⟨b,c,r,s,_⟩ := e
    exact Descent.below r (.inr rfl) (Descent.below s (.inr rfl) h)
  rcases k with ⟨k,h⟩|⟨k,m,r⟩|⟨k,i,j,q,⟨mi,ai⟩,mj,aj⟩|⟨k,n,s,m,r⟩
  · exact B.leaf_read num k h
  · obtain ⟨u,rfl,h,ds,e,t⟩ := B.read_arity (four _ m (path k (k := 0) rfl)) r
    obtain ⟨x,l,v⟩ := B.read_node k
    exact ⟨x,a,l,close B.source t num (p := u) (.inr (.inl ⟨v,e,h⟩))⟩
  · obtain ⟨i,rfl,hi⟩ := B.read_arity (six _ mi (path k (k := 2)
      (Descent.below (k := 0) q (.inl rfl) rfl))) ai
    obtain ⟨j,rfl,hj⟩ := B.read_arity (six _ mj (path k (k := 2)
      (Descent.below (k := 0) q (.inr rfl) rfl))) aj
    obtain ⟨u,rfl,b⟩ := B.read_pair q
    obtain ⟨x,l,v⟩ := B.read_node k
    exact ⟨x,a,l,fork_close B.source num v b hi hj⟩
  · obtain ⟨u,y,rfl,t⟩ := four _ m (path k (k := 0) rfl)
    obtain ⟨_,g⟩ := (B.arity u y).mp t.1
    obtain ⟨_,v⟩ := r
    obtain rfl := g.fst v
    obtain ⟨x,l,b⟩ := B.read_node k
    obtain ⟨h,ds,e,z⟩ := t
    exact ⟨x,a,l,close B.source z num (p := u)
      (.inr (.inr (.inr ⟨b,y,(B.succ _ _).mpr s,e,h⟩)))⟩

theorem all_read (tree : Tree T d) (bad : W)
    (sep : ∀ x, Mem T x bad ↔ Mem T x d ∧ ¬ B.Read x)
    (x : W) (m : Mem T x d) : B.Read x := by
  by_contra h
  apply no_descent B.target bad ⟨x,(sep _).mpr ⟨m,h⟩⟩
  intro z l
  obtain ⟨q,k⟩ := (sep _).mp l
  by_contra fail
  apply k
  apply B.climb (tree _ q)
  · intro u m p
    exact Classical.byContradiction fun b => fail (.inl ⟨u,(sep _).mpr ⟨m,b⟩,p⟩)
  intro u m p
  exact Classical.byContradiction fun b => fail (.inr ⟨u,(sep _).mpr ⟨m,b⟩,p⟩)

end Origin

namespace Bound

/-- The formula tested at slot 0 has arbitrary arity. Slot 13 names
the smaller head, so the entire check is a bounded predicate. -/
def candidate := (.ex 1 (well 0 1) : Formula)
def syntaxIn : Formula := .and (bel 0 13) (HeadTest.form candidate)

theorem syntax_small : Matrix true syntaxIn := .both (.mem 0 13) (HeadTest.small _)

theorem syntax_fresh : ¬syntaxIn.free false 2 :=
  fun h => h.elim (by simp [bel,free]) (HeadTest.fresh candidate)

theorem slot_one (p : Formula) : ¬(HeadTest.form p).free false 1 := by
  have ne (i) : 1 ≠ HeadTest.slot i := by unfold HeadTest.slot; split_ifs <;> omega
  induction p <;> simp_all [HeadTest.form,free,bounded,bel]

theorem syntax_one : ¬syntaxIn.free false 1 :=
  fun h => h.elim (by simp [bel,free]) (slot_one candidate)

def env (H : HeadData V) : ℕ → U := update (fun _ => H.omega) 13 H.carrier

theorem test_old (H : HeadData V) (f : Old V) :
    EdgeCode.Sat V syntaxIn (update (env H) 0 f.val) ↔ ∃ y, Well (part V) f y := by
  let ρ : ℕ → Old V := update (fun _ => ⟨H.omega,H.shared⟩) 0 f
  have fit : HeadTest.Fits H ρ (update (env H) 0 f.val) := by
    constructor
    · simp [env]
    intro i
    by_cases h : i = 0
    · subst i; simp [ρ,env,HeadTest.slot]
    by_cases l : i = 1
    · subst i; simp [ρ,env,HeadTest.slot]
    simp (disch := omega) only [ρ,env,HeadTest.slot,if_neg h,if_neg l,update_of_ne]
  have raw := HeadTest.correct (p := candidate) (.exists' _ rfl (well_matrix _ _)) fit
  have hit := (H.old f.val).mp f.property
  change Mem V (update (env H) 0 f.val 0) (update (env H) 0 f.val 13) ∧
    EdgeCode.Sat V (HeadTest.form candidate) (update (env H) 0 f.val) ↔ _
  rw [raw]
  simp (disch := decide) only [env,update_self,update_of_ne,and_iff_right hit,
    candidate,ρ,Real,well_real]

def includeHead (H : HeadData V) : Passage (part V) V where
  e := ⟨Subtype.val,Subtype.val_injective⟩
  mem _ _ := Iff.rfl
  down x y m := ⟨⟨y,H.closed x.property m⟩,rfl⟩
  finite x := by
    constructor
    · intro u a b
      exact H.least.2 a b _ (u _ H.omega_head.1)
    · intro u a b
      exact H.omega_head.2 a b _ (u _ H.least.1)

variable (H : HeadData V) (G : HeadData T) (e : U ↪ W)
    (mem : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))
    (down : ∀ y z, Mem T z (e y) → ∃ x, e x = z)
    (w : e H.omega = G.omega)

def passage (H : HeadData V) (G : HeadData T) (e : U ↪ W)
    (mem : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))
    (down : ∀ y z, Mem T z (e y) → ∃ x, e x = z)
    (w : e H.omega = G.omega) : Passage V T where
  e := e
  mem := mem
  down := down
  finite x := by
    constructor
    · intro l a b
      exact G.least.2 a b _ (w ▸ (mem _ _).mp (l _ H.least.1))
    intro l a b
    apply H.least.2 _ b
    apply (mem _ _).mpr
    rw [w]
    exact l _ G.least.1

def origin (H : HeadData V) (G : HeadData T) (e : U ↪ W)
    (mem : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))
    (down : ∀ y z, Mem T z (e y) → ∃ x, e x = z)
    (w : e H.omega = G.omega) : Origin (part V) T where
  e := ⟨fun x => e x.val,e.injective.comp Subtype.val_injective⟩
  mem x y := mem x.val y.val
  down x y m := by
    obtain ⟨u,rfl⟩ := down _ _ m
    exact ⟨⟨u,H.closed x.property ((mem _ _).mpr m)⟩,rfl⟩
  finite x := ((includeHead H).finite x).trans ((passage H G e mem down w).finite x.val)
  source := H.model
  target := G
  numbers y h := by
    rw [← w] at h
    obtain ⟨u,rfl⟩ := down _ _ h
    exact ⟨⟨u,H.closed H.shared ((mem _ _).mpr h)⟩,rfl⟩

include H G mem down w

theorem test_iff (f : W) :
    EdgeCode.Sat T syntaxIn (update (e ∘ env H) 0 f) ↔ (origin H G e mem down w).Read f := by
  have given (x : Old V) : EdgeCode.Sat T syntaxIn (update (e ∘ env H) 0 (e x.val)) ↔
      ∃ y, Well (part V) x y := by
    have b := syntax_small.absolute (V := V) (T := T) (D := fun _ => True)
      (E := fun _ => True) (ζ := fun _ _ => False) (θ := fun _ _ => False)
      (σ := update (env H) 0 x.val) (ρ := update (e ∘ env H) 0 (e x.val)) e mem down
      (by intro i; by_cases l : i = 0 <;> simp [l])
    exact b.symm.trans (test_old H x)
  constructor
  · intro b
    have inside : Mem T f (e H.carrier) := by
      have hit := (show Mem T (update (e ∘ env H) 0 f 0) (update (e ∘ env H) 0 f 13) from b.1)
      simpa [env] using hit
    obtain ⟨x,rfl⟩ := down H.carrier _ inside
    let v : Old V := ⟨x,(H.old _).mpr ((mem _ _).mpr inside)⟩
    obtain ⟨y,k⟩ := (given v).mp b
    exact ⟨v,y,rfl,k⟩
  · rintro ⟨x,y,rfl,t⟩
    exact (given x).mpr ⟨y,t⟩

theorem failures (d : W) : ∃ b, ∀ x, Mem T x b ↔
    Mem T x d ∧ ¬ (origin H G e mem down w).Read x := by
  let ρ := update (e ∘ env H) 1 d
  obtain ⟨s,a⟩ := separate G _ (.neg syntax_small) syntax_fresh ρ
  refine ⟨s,fun x => (a _).trans ?_⟩
  unfold ρ
  rw [update_self,Real,update_comm (by decide : (1:ℕ) ≠ 0),real_update syntax_one]
  exact and_congr Iff.rfl (not_congr (test_iff H G e mem down w x))

end Bound

variable (H : HeadData V) (G : HeadData T) (e : U ↪ W)
    (mem : ∀ x y, Mem V x y ↔ Mem T (e x) (e y))
    (down : ∀ y z, Mem T z (e y) → ∃ x, e x = z)
    (w : e H.omega = G.omega)

include H G mem down w

theorem old_preimage {f n : W} (h : Well T f n) :
    ∃ x y : Old V, e x.val = f ∧ e y.val = n ∧ Well (part V) x y := by
  obtain ⟨⟨u,p⟩,d,m,t⟩ := h
  obtain ⟨bad,sep⟩ := Bound.failures H G e mem down w d
  let B := Bound.origin H G e mem down w
  obtain ⟨x,y,rfl,q⟩ := B.all_read t bad sep f m
  obtain ⟨_,s⟩ := (B.arity _ _).mp q.1
  exact ⟨x,y,rfl,p.fst s,q⟩

/-- Even formulas from the larger universe have preimages. -/
theorem well_preimage {f n : W} (h : Well T f n) :
    ∃ x y : U, e x = f ∧ e y = n ∧ Well V x y := by
  obtain ⟨x,y,a,b,t⟩ := old_preimage H G e mem down w h
  exact ⟨x.val,y.val,a,b,(Bound.includeHead H).well_up t⟩

theorem well_absolute (f n : U) : Well V f n ↔ Well T (e f) (e n) := by
  refine ⟨(Bound.passage H G e mem down w).well_up,fun h => ?_⟩
  obtain ⟨x,y,a,b,t⟩ := well_preimage H G e mem down w h
  obtain rfl := e.injective a
  obtain rfl := e.injective b
  exact t

omit G mem down w in
theorem well_old {f n : U} (h : Well V f n) :
    ∃ x y : Old V, x.val = f ∧ y.val = n ∧ Well (part V) x y :=
  old_preimage H H (Function.Embedding.refl U) (fun _ _ => Iff.rfl)
    (fun _ y _ => ⟨y,rfl⟩) rfl h

omit G mem down w in
theorem head_well (f n : Old V) : Well (part V) f n ↔ Well V f.val n.val := by
  refine ⟨(Bound.includeHead H).well_up,fun h => ?_⟩
  obtain ⟨x,y,a,b,t⟩ := well_old H h
  obtain rfl := Subtype.ext a
  obtain rfl := Subtype.ext b
  exact t

#print axioms Descent.no_descent
#print axioms Passage.well_up
#print axioms Bound.failures
#print axioms old_preimage
#print axioms well_preimage
#print axioms well_absolute
#print axioms head_well

end OmegaY.PTO.Gap.Thin.Parse
