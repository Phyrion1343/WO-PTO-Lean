import OneYTruth.Gap.HistoryRoom

/-!
# Compatible truth tables on internal parse trees

A partial table is attached to a parse tree containing all children
of all its nodes. Tables agree on every common node, not only on
nodes with standard codes. Their union is therefore correct on the
union of their trees. All disagreement sets are obtained by bounded
separation in the given head.
-/
namespace OmegaY.PTO.Gap.Thin.Truth
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {a d f n p v t s b i j x y z g c u r : U}

def ValidAt (V : ℕ → U → U → Prop) (d f v n : U) :=
  Mem V v d ∧ Graph.OnDomain V v n ∧ Arity V f n

def Part (V : ℕ → U → U → Prop) (a d b t : U) :=
  Tree V b ∧
  (∀ z, Mem V z t → ∃ f v n, Graph.Pair V z f v ∧ Mem V f b ∧ ValidAt V d f v n) ∧
  ∀ f v n, Mem V f b → ValidAt V d f v n →
    (Graph.Entry V t f v ↔ Eval V a d t f v n)

theorem Part.admits (h : Part V a d b t) (e : Graph.Entry V t f v) :
    Mem V f b ∧ ∃ n, ValidAt V d f v n := by
  obtain ⟨z,m,p⟩ := e
  obtain ⟨u,w,n,q,g,r⟩ := h.2.1 _ m
  obtain ⟨rfl,rfl⟩ := p.injective q
  exact ⟨g,n,r⟩

def Common (V : ℕ → U → U → Prop) (b c r : U) :=
  ∀ x, Mem V x r ↔ Mem V x b ∧ Mem V x c

theorem common_exists (H : HeadData V) (b c : U) : ∃ r, Common V b c r := by
  let σ : ℕ → U := update (fun _ => b) 8 c
  obtain ⟨r,h⟩ := separate H _ (.mem 0 8) (by simp [bel,free]) σ
  exact ⟨r,h⟩

theorem Common.good (h : Common V b c r) (H : HeadData V) (l : Good V b f)
    (k : Good V c f) : Good V r f := by
  obtain ⟨n,p,u,v⟩ := l
  refine ⟨n,p,u,?_⟩
  rcases v with e|⟨e,m,a⟩|⟨e,i,j,q,⟨mi,ai⟩,mj,aj⟩|⟨e,z,s,m,a⟩
  · exact .inl e
  · have v : Child V c n p := k.args H e
    exact .inr (.inl ⟨e,(h _).mpr ⟨m,v.1⟩,a⟩)
  · have v : Fork V c n p := k.args H e
    obtain ⟨x,y,w,l,r⟩ := v
    obtain ⟨rfl,rfl⟩ := q.injective w
    exact .inr (.inr (.inl ⟨e,i,j,q,⟨(h _).mpr ⟨mi,l.1⟩,ai⟩,(h _).mpr ⟨mj,r.1⟩,aj⟩))
  have v : Quant V c n p := k.args H e
  obtain ⟨_,_,m',_⟩ := v
  exact .inr (.inr (.inr ⟨e,z,s,(h _).mpr ⟨m,m'⟩,a⟩))

theorem Part.agree (H : HeadData V) (h : Part V a d b t) (k : Part V a d c s)
    (l : Mem V f b) (e : Mem V f c) : Agree V d t s f := by
  obtain ⟨r,y⟩ := common_exists H b c
  obtain ⟨bad,sep⟩ := separate_bad H r d t s
  by_contra no
  apply Parse.Descent.no_descent H bad ⟨f,(sep _).mpr ⟨(y _).mpr ⟨l,e⟩,no⟩⟩
  intro x m
  obtain ⟨p,q⟩ := (sep _).mp m
  by_contra fail
  have four (u) (a : Mem V u r) (z : Parse.Descent.Path V 4 x u) : Agree V d t s u :=
    Classical.byContradiction fun n => fail (.inl ⟨u,(sep _).mpr ⟨a,n⟩,z⟩)
  have six (u) (a : Mem V u r) (z : Parse.Descent.Path V 6 x u) : Agree V d t s u :=
    Classical.byContradiction fun n => fail (.inr ⟨u,(sep _).mpr ⟨a,n⟩,z⟩)
  obtain ⟨u,w⟩ := (y _).mp p
  have g := y.good H (h.1 _ u) (k.1 _ w)
  apply q
  intro v mv
  constructor
  · intro z
    obtain ⟨n,j⟩ := (h.admits z).2
    exact (k.2.2 _ _ _ w j).mpr (Eval.move H g mv four six ((h.2.2 _ _ _ u j).mp z))
  intro z
  obtain ⟨n,j⟩ := (k.admits z).2
  exact (h.2.2 _ _ _ u j).mpr (Eval.move H g mv (fun x l e => (four x l e).rev)
    (fun x l e => (six x l e).rev) ((k.2.2 _ _ _ w j).mp z))

def Union (V : ℕ → U → U → Prop) (x y z : U) :=
  ∀ u, Mem V u z ↔ Mem V u x ∨ Mem V u y

theorem Union.rev (h : Union V x y z) : Union V y x z :=
  fun _ => (h _).trans or_comm

theorem Union.entry (h : Union V x y z) :
    Graph.Entry V z f v ↔ Graph.Entry V x f v ∨ Graph.Entry V y f v := by
  constructor
  · rintro ⟨u,m,p⟩
    exact ((h _).mp m).imp (fun a => ⟨u,a,p⟩) (fun a => ⟨u,a,p⟩)
  rintro (⟨u,m,p⟩|⟨u,m,p⟩)
  · exact ⟨u,(h _).mpr (.inl m),p⟩
  exact ⟨u,(h _).mpr (.inr m),p⟩

def CorrectOn (V : ℕ → U → U → Prop) (a d t f : U) :=
  ∀ v n, ValidAt V d f v n → (Graph.Entry V t f v ↔ Eval V a d t f v n)

theorem Part.transfer (H : HeadData V) (h : Part V a d b t)
    (same : ∀ x, Mem V x b → Agree V d t s x) (l : Mem V f b) :
    CorrectOn V a d s f := by
  intro v n m
  have g := h.1 _ l
  rw [←same f l v m.1,h.2.2 f v n l m]
  exact ⟨Eval.move H g m.1 (fun u l _ => same u l) (fun u l _ => same u l),
    Eval.move H g m.1 (fun u l _ => (same u l).rev) (fun u l _ => (same u l).rev)⟩

theorem Part.union_agree (H : HeadData V) (h : Part V a d b t) (k : Part V a d c s)
    (u : Union V t s r) (l : Mem V f b) : Agree V d t r f := by
  intro v m
  rw [u.entry]
  exact ⟨.inl,fun j => j.elim id (fun e => (h.agree H k l (k.admits e).1 v m).mpr e)⟩

theorem Part.merge (H : HeadData V) (h : Part V a d b t) (k : Part V a d c s)
    (l : Union V b c g) (v : Union V t s r) : Part V a d g r := by
  have left := fun x (m : Mem V x b) => (l x).mpr (.inl m)
  have right := fun x (m : Mem V x c) => (l x).mpr (.inr m)
  refine ⟨fun x m => ((l x).mp m).elim (fun y => (h.1 _ y).mono left)
    (fun y => (k.1 _ y).mono right),?_,?_⟩
  · intro z m
    rcases (v _).mp m with m|m
    · obtain ⟨f,w,n,p,e,d⟩ := h.2.1 _ m
      exact ⟨_,_,_,p,left _ e,d⟩
    obtain ⟨f,w,n,p,e,d⟩ := k.2.1 _ m
    exact ⟨_,_,_,p,right _ e,d⟩
  intro f w n m p
  rcases (l _).mp m with m|m
  · exact h.transfer H (fun _ x => h.union_agree H k v x) m w n p
  exact k.transfer H (fun _ x => k.union_agree H h v.rev x) m w n p


def Grow (V : ℕ → U → U → Prop) (a d f t s : U) :=
  ∀ z, Mem V z s ↔ Mem V z t ∨
    ∃ v n, Graph.Pair V z f v ∧ ValidAt V d f v n ∧ Eval V a d t f v n

theorem Grow.entry (H : HeadData V) (h : Grow V a d f t s)
    (p : ValidAt V d x y n) :
    Graph.Entry V s x y ↔ Graph.Entry V t x y ∨ x = f ∧ Eval V a d t f y n := by
  constructor
  · rintro ⟨z,m,q⟩
    rcases (h _).mp m with u|⟨v,b,t',c,e⟩
    · exact .inl ⟨z,u,q⟩
    obtain ⟨rfl,rfl⟩ := q.injective t'
    obtain rfl := Val.same_length H p.2.1 c.2.1
    exact .inr ⟨rfl,e⟩
  rintro (⟨z,m,q⟩|⟨rfl,e⟩)
  · exact ⟨z,(h _).mpr (.inl m),q⟩
  obtain ⟨z,l⟩ := pair_exists H x y
  exact ⟨z,(h _).mpr (.inr ⟨y,n,l,p,e⟩),l⟩

theorem Grow.agree (h : Grow V a d f t s) (e : x ≠ f) : Agree V d t s x := by
  intro v _
  constructor
  · rintro ⟨z,m,q⟩
    exact ⟨z,(h _).mpr (.inl m),q⟩
  rintro ⟨z,m,q⟩
  rcases (h _).mp m with u|⟨_,_,p,_⟩
  · exact ⟨z,u,q⟩
  exact (e (q.injective p).1).elim

theorem Part.grow (H : HeadData V) (h : Part V a d b t)
    (no : ¬Mem V f b) (good : Good V b f) (k : Add V b c f)
    (u : Grow V a d f t s) : Part V a d c s := by
  have same (x : U) (m : Mem V x b) := u.agree (x := x) (fun q => no (q ▸ m))
  have sub (x : U) (m : Mem V x b) := (k _).mpr (.inl m)
  refine ⟨?_,?_,?_⟩
  · intro z m
    rcases (k _).mp m with r|rfl
    · exact (h.1 _ r).mono sub
    exact good.mono sub
  · intro z m
    rcases (u _).mp m with r|⟨v,n,p,e,_⟩
    · obtain ⟨x,v,n,p,q,l⟩ := h.2.1 _ r
      exact ⟨x,v,n,p,sub _ q,l⟩
    exact ⟨f,v,n,p,(k _).mpr (.inr rfl),e⟩
  intro x v n m q
  rcases (k _).mp m with r|rfl
  · exact h.transfer H same r _ _ q
  have old : ¬Graph.Entry V t x v := fun l => no (h.admits l).1
  rw [u.entry H q,or_iff_right old,and_iff_right rfl]
  exact ⟨Eval.move H good q.1 (fun _ l _ => same _ l) (fun _ l _ => same _ l),
    Eval.move H good q.1 (fun _ l _ => (same _ l).rev) (fun _ l _ => (same _ l).rev)⟩

def Supplied (V : ℕ → U → U → Prop) (a d r f : U) :=
  ∃ b t, Mem V b r ∧ Mem V t r ∧ Mem V f b ∧ Part V a d b t

def Joined (V : ℕ → U → U → Prop) (a d r u : U) :=
  ∀ z, Mem V z u ↔ ∃ b t, Mem V b r ∧ Mem V t r ∧ Mem V z t ∧ Part V a d b t

theorem Joined.agree (H : HeadData V) (z : Joined V a d r u)
    (mb : Mem V b r) (mt : Mem V t r) (h : Part V a d b t)
    (m : Mem V f b) : Agree V d t u f := by
  intro v q
  constructor
  · rintro ⟨x,l,p⟩
    exact ⟨x,(z _).mpr ⟨b,t,mb,mt,l,h⟩,p⟩
  rintro ⟨x,l,p⟩
  obtain ⟨c,s,_,_,g,k⟩ := (z _).mp l
  have n : Graph.Entry V s f v := ⟨x,g,p⟩
  exact (h.agree H k m (k.admits n).1 v q).mpr n

theorem Joined.row (H : HeadData V) (z : Joined V a d r u)
    (dom : Val.Domain V a d) (all : ∀ f n, Well V f n → Supplied V a d r f) :
    RowTest V a d u := by
  refine ⟨dom,?_,?_⟩
  · intro x l
    obtain ⟨b,t,_,_,g,h⟩ := (z _).mp l
    obtain ⟨f,v,n,p,q,m,d',e⟩ := h.2.1 _ g
    exact ⟨f,v,n,p,m,d',e,b,q,h.1⟩
  intro f v n m
  obtain ⟨b,t,mb,mt,q,h⟩ := all _ _ m.2.2
  exact h.transfer H (fun _ p => z.agree H mb mt h p) q _ _ ⟨m.1,m.2.1,m.2.2.1⟩

#print axioms Part.agree
#print axioms Part.merge
#print axioms Part.grow
#print axioms Joined.row
end OmegaY.PTO.Gap.Thin.Truth
