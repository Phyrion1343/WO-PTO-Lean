import OneYTruth.Gap.SetTreeRelation

/-!
# Pointed relations modulo internal bisimulation

The witness of a bisimulation is a real of the model. Full comprehension
is used to code the union of all such relations for fixed graphs, so
equality in the quotient agrees with having the same members.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

variable {p q t : Point A} {a b : X → Point A}

def Match (g h : Diagram A) (c : N → N → Prop) (i j : N) :=
  (∀ x, Link g x i → ∃ y, Link h y j ∧ c x y) ∧
  (∀ y, Link h y j → ∃ x, Link g x i ∧ c x y)

def Bisim (g h : Diagram A) (c : N → N → Prop) :=
  ∀ i j, c i j → Match g h c i j

def Same (p q : Point A) :=
  ∃ c : R D, Bisim p.graph q.graph (Edge A c) ∧ Edge A c p.root q.root

theorem same_of {c : N → N → Prop}
    (d : ∀ {X : Type} {Γ : Ctx D X} {x y : X → N}, Term Γ.num x → Term Γ.num y →
      Def A Γ (fun z => c (x z) (y z)))
    (b : Bisim p.graph q.graph c) (h : c p.root q.root) : Same p q := by
  obtain ⟨r,e⟩ := encode (P := c) (A := A) (fun _ _ => d)
  have k : Edge A r = c := funext fun x => funext fun y => propext (e x y)
  exact ⟨r, k.symm ▸ b,(e _ _).mpr h⟩

theorem Same.refl (p : Point A) : Same p p := by
  refine same_of (c := Eq) (fun a b => Def.eq A a b) ?_ rfl
  rintro i _ rfl
  exact ⟨fun x h => ⟨x,h,rfl⟩,fun y h => ⟨y,h,rfl⟩⟩

theorem Same.symm (h : Same p q) : Same q p := by
  obtain ⟨c,b,e⟩ := h
  refine same_of (c := fun x y => Edge A c y x)
    (fun a b => Def.edge A (Term.const _) b a) ?_ e
  exact fun x y a => ⟨(b y x a).2,(b y x a).1⟩

theorem Same.trans (h : Same p q) (k : Same q t) : Same p t := by
  obtain ⟨c,b,e⟩ := h
  obtain ⟨d,f,l⟩ := k
  refine same_of (c := fun x y => ∃ z, Edge A c x z ∧ Edge A d z y)
    ?_ ?_ ⟨_,e,l⟩
  · intro X Γ x y a g
    refine exN ?_
    intro Y Δ π m z s
    exact (Def.edge A (Term.const _) (m.num a) s).and (Def.edge A (Term.const _) s (m.num g))
  rintro i j ⟨k,a,u⟩
  constructor
  · intro x m
    obtain ⟨z,n,r⟩ := (b _ _ a).1 x m
    obtain ⟨y,v,w⟩ := (f _ _ u).1 z n
    exact ⟨y,v,z,r,w⟩
  intro y v
  obtain ⟨z,n,w⟩ := (f _ _ u).2 y v
  obtain ⟨x,m,r⟩ := (b _ _ a).2 z n
  exact ⟨x,m,z,r,w⟩

theorem Def.bisim {g h : X → Diagram A}
    (l : Term Γ.real (fun x => (g x).rel)) (k : Term Γ.real (fun x => (h x).rel))
    (c : Term Γ.real r) :
    Def A Γ (fun x => Bisim (g x) (h x) (Edge A (r x))) := by
  refine allN ?_
  intro Y Δ π m i a
  refine allN ?_
  intro Z Θ ρ n j b
  let f := m.trans n
  refine (Def.edge A (f.real c) (n.num a) b).imp (Def.and (allN ?_) (allN ?_))
  · intro T Λ τ w x d
    refine (Def.edge A ((f.trans w).real l) d ((n.trans w).num a)).imp (SetTree.exN ?_)
    intro S Ξ σ o y e
    exact (Def.edge A ((f.trans (w.trans o)).real k) e ((w.trans o).num b)).and
      (Def.edge A ((f.trans (w.trans o)).real c) (o.num d) e)
  intro T Λ τ w y e
  refine (Def.edge A ((f.trans w).real k) e (w.num b)).imp (SetTree.exN ?_)
  intro S Ξ σ o x d
  exact (Def.edge A ((f.trans (w.trans o)).real l) d ((n.trans (w.trans o)).num a)).and
    (Def.edge A ((f.trans (w.trans o)).real c) d (o.num e))

theorem Def.same (l : Visible Γ a) (k : Visible Γ b) :
    Def A Γ (fun x => Same (a x) (b x)) := by
  refine SetTree.exR ?_
  intro Y Δ π m c d
  exact (Def.bisim (g := fun y => (a (π y)).graph) (h := fun y => (b (π y)).graph)
    (m.real l.1) (m.real k.1) d).and (Def.edge A d (m.num l.2) (m.num k.2))

theorem Same.unfold (h : Same p q) :
    Match p.graph q.graph (fun x y => Same (child p x) (child q y)) p.root q.root := by
  obtain ⟨c,b,e⟩ := h
  constructor
  · intro x a
    obtain ⟨y,d,t⟩ := (b _ _ e).1 _ a
    exact ⟨y,d,c,b,t⟩
  intro y d
  obtain ⟨x,a,t⟩ := (b _ _ e).2 _ d
  exact ⟨x,a,c,b,t⟩

theorem Same.fold
    (h : Match p.graph q.graph (fun x y => Same (child p x) (child q y)) p.root q.root) :
    Same p q := by
  refine same_of (c := fun x y => Same (child p x) (child q y) ∨ x = p.root ∧ y = q.root)
    ?_ ?_ (.inr ⟨rfl,rfl⟩)
  · intro X Γ x y l k
    exact (Def.same ((Visible.const Γ p).child l) ((Visible.const Γ q).child k)).or
      ((Def.eq A l (Term.const _)).and (Def.eq A k (Term.const _)))
  intro i j b
  have m : Match p.graph q.graph (fun x y => Same (child p x) (child q y)) i j := by
    rcases b with b|⟨rfl,rfl⟩
    · exact b.unfold
    exact h
  constructor
  · intro x a
    obtain ⟨y,d,t⟩ := m.1 _ a
    exact ⟨y,d,.inl t⟩
  intro y d
  obtain ⟨x,a,t⟩ := m.2 _ d
  exact ⟨x,a,.inl t⟩

def ident (A : Arithmetic W D) : Setoid (Point A) :=
  ⟨Same,Same.refl,fun h => h.symm,fun h k => h.trans k⟩

def Obj (A : Arithmetic W D) := Quotient (ident A)

def elem (p : Point A) : Obj A := Quotient.mk _ p

theorem elem_eq : elem p = elem q ↔ Same p q := Quotient.eq

theorem points (x : Obj A) : ∃ p : Point A, elem p = x := Quotient.exists_rep x

def mem (x y : Obj A) : Prop :=
  ∃ p : Point A, elem p = y ∧ ∃ i, Link p.graph i p.root ∧ elem (child p i) = x

theorem mem_elem {x : Obj A} :
    mem x (elem p) ↔ ∃ i, Link p.graph i p.root ∧ elem (child p i) = x := by
  refine ⟨?_,fun h => ⟨p,rfl,h⟩⟩
  rintro ⟨q,k,i,h,rfl⟩
  obtain ⟨j,l,e⟩ := (elem_eq.mp k).unfold.1 _ h
  exact ⟨_,l,(elem_eq.mpr e).symm⟩

theorem ext {x y : Obj A} (h : ∀ u, mem u x ↔ mem u y) : x = y := by
  obtain ⟨p,rfl⟩ := points x
  obtain ⟨q,rfl⟩ := points y
  apply elem_eq.mpr
  apply Same.fold
  constructor
  · intro i l
    obtain ⟨j,k,e⟩ := mem_elem.mp ((h _).mp (mem_elem.mpr ⟨i,l,rfl⟩))
    exact ⟨_,k,elem_eq.mp e.symm⟩
  intro j k
  obtain ⟨i,l,e⟩ := mem_elem.mp ((h _).mpr (mem_elem.mpr ⟨j,k,rfl⟩))
  exact ⟨_,l,elem_eq.mp e⟩

theorem Def.belong (l : Visible Γ a) (k : Visible Γ b) :
    Def A Γ (fun x => SetTree.mem (elem (a x)) (elem (b x))) := by
  have d : Def A Γ (fun x => ∃ i, Link (b x).graph i (b x).root ∧
      Same (child (b x) i) (a x)) := by
    refine SetTree.exN ?_
    intro Y Δ π m i h
    exact (Def.edge A (m.real k.1) h (m.num k.2)).and
      (Def.same ((k.comp m).child h) (l.comp m))
  exact d.congr fun _ => by simp only [mem_elem,elem_eq]

theorem Def.point_eq (l : Visible Γ a) (k : Visible Γ b) :
    Def A Γ (fun x => elem (a x) = elem (b x)) :=
  (Def.same l k).congr fun _ => elem_eq.symm

theorem induction {P : Obj A → Prop}
    (h : ∀ g : Diagram A, D (fun i => P (elem ⟨g,i⟩)))
    (s : ∀ x, (∀ y, mem y x → P y) → P x) : ∀ x, P x := by
  intro x
  obtain ⟨⟨g,i⟩,rfl⟩ := points x
  apply g.ind _ (h g) _ i
  intro j t
  apply s
  intro y m
  obtain ⟨k,l,rfl⟩ := mem_elem.mp m
  exact t k l

theorem regular (x : Obj A) (n : ∃ z, mem z x) :
    ∃ z, mem z x ∧ ∀ w, mem w z → ¬mem w x := by
  obtain ⟨p,rfl⟩ := points x
  obtain ⟨z,m⟩ := n
  by_contra h
  apply induction (P := fun y => ¬mem y (elem p)) ?_ ?_ z m
  · intro g
    exact (Def.belong (a := fun i => ⟨g,i⟩) ⟨Term.const g.rel, arg D⟩
      (Visible.const _ p)).neg.close
  exact fun y ih hy => h ⟨y,hy,ih⟩

#print axioms ext
#print axioms regular

end OmegaY.PTO.Gap.SetTree
