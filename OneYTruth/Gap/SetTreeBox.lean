import OneYTruth.Gap.SetTreeQuotient

/-!
# Adjoining an internally supported set of roots

For any fixed relation, all its pointed values together form a set.
A real can restrict this construction to an arbitrary internal family
of nodes. Adding a root preserves internal induction.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

def node (g : Diagram A) (i : N) : Obj A := elem ⟨g,i⟩

theorem mem_node {g : Diagram A} {z : Obj A} {i : N} :
    mem z (node g i) ↔ ∃ j, Link g j i ∧ node g j = z := mem_elem

theorem node_def (Γ : Ctx D X) (g : Diagram A) (u : X → N) (l : Term Γ.num u) :
    Visible Γ (fun x => (⟨g,u x⟩ : Point A)) := ⟨Term.const g.rel,l⟩

theorem node_map {g h : Diagram A} (f : N → N)
    (d : ∀ {X : Type} {Γ : Ctx D X} {x y : X → N}, Term Γ.num x → Term Γ.num y →
      Def A Γ (fun z => f (x z) = y z))
    (e : ∀ i j, Link h j (f i) ↔ ∃ k, Link g k i ∧ f k = j) (i : N) :
    node g i = node h (f i) := by
  apply elem_eq.mpr
  refine same_of (c := fun x y => f x = y) d ?_ rfl
  rintro a _ rfl
  refine ⟨fun x t => ⟨_,(e _ _).mpr ⟨_,t,rfl⟩,rfl⟩,fun y t => (e _ _).mp t⟩

theorem pull {f : N → N}
    (d : ∀ {X : Type} {Γ : Ctx D X} {x y : X → N}, Term Γ.num x → Term Γ.num y →
      Def A Γ (fun z => f (x z) = y z))
    {P : N → Prop} (p : D P) : D (fun x => P (f x)) := by
  have t : Def A (single D) (fun x => ∃ y, f x = y ∧ P y) := by
    refine exN ?_
    intro Y Δ π m y h
    exact (d (m.num (arg D)) h).and (Def.mem A h (Term.const (⟨P,p⟩ : R D)))
  exact (t.congr (Q := fun x => P (f x)) fun _ => by simp).close

def AddRoot (g : Diagram A) (P : N → Prop) (i j : N) :=
  ∃ x, A.raw.S x = i ∧
    ((j = A.raw.zero ∧ P x) ∨ ∃ y, A.raw.S y = j ∧ Link g x y)

theorem add_root {g : Diagram A} {P : N → Prop} (p : D P) :
    ∃ h : Diagram A, ∀ i j, Link h i j ↔ AddRoot g P i j := by
  have d : ∀ {X : Type} {Γ : Ctx D X} (x y : X → N), Term Γ.num x → Term Γ.num y →
      Def A Γ (fun z => AddRoot g P (x z) (y z)) := by
    intro X Γ x y l r
    refine exN ?_
    intro Y Δ π m v b
    refine (Def.succ A b (m.num l)).and
      (((Def.eq A (m.num r) (Term.const _)).and
        (Def.mem A b (Term.const (⟨P,p⟩ : R D)))).or (exN ?_))
    intro Z Θ ρ n u a
    exact (Def.succ A a ((m.trans n).num r)).and
      (Def.edge A (Term.const g.rel) (n.num b) a)
  obtain ⟨r,e⟩ := encode (P := AddRoot g P) (A := A) d
  have ind : Induct D (Edge A r) := by
    intro S a b
    have h (x) : S (A.raw.S x) := by
      apply g.ind _ (pull (f := A.raw.S) (A := A) (fun l r => Def.succ A l r) a) _ x
      intro i k
      apply b
      intro y t
      obtain ⟨u,rfl,l⟩ := (e _ _).mp t
      rcases l with ⟨q,_⟩|⟨v,w,m⟩
      · exact (A.succ_ne _ q).elim
      obtain rfl := A.succ_inj w
      exact k _ m
    intro x
    rcases A.pred x with rfl|⟨y,rfl⟩
    · apply b
      intro z t
      obtain ⟨u,rfl,_⟩ := (e _ _).mp t
      exact h _
    exact h _
  exact ⟨⟨r,ind⟩,e⟩

theorem box (g : Diagram A) {P : N → Prop} (p : D P) :
    ∃ y : Obj A, ∀ z, mem z y ↔ ∃ i, P i ∧ node g i = z := by
  obtain ⟨h,k⟩ := add_root (g := g) p
  have sh (i) : node g i = node h (A.raw.S i) := by
    refine node_map _ (fun a b => Def.succ A a b) ?_ _
    intro u v
    rw [k]
    constructor
    · rintro ⟨x,rfl,⟨m,_⟩|⟨y,q,t⟩⟩
      · exact (A.succ_ne _ m).elim
      obtain rfl := A.succ_inj q
      exact ⟨_,t,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨x,rfl,.inr ⟨u,rfl,m⟩⟩
  refine ⟨node h A.raw.zero,fun z => ?_⟩
  rw [mem_node]
  constructor
  · rintro ⟨i,t,rfl⟩
    obtain ⟨x,rfl,l⟩ := (k _ _).mp t
    rcases l with ⟨_,p⟩|⟨y,q,_⟩
    · exact ⟨x,p,sh _⟩
    exact (A.succ_ne _ q).elim
  rintro ⟨i,p,rfl⟩
  exact ⟨_,(k _ _).mpr ⟨i,rfl,.inl ⟨rfl,p⟩⟩,(sh _).symm⟩

theorem cover (g : Diagram A) :
    ∃ y : Obj A, ∀ z, mem z y ↔ ∃ i, node g i = z := by
  obtain ⟨y,h⟩ := box g (Def.top A (single D)).close
  exact ⟨y,fun z => by simp only [h,true_and]⟩

theorem separate {P : Obj A → Prop} (x : Obj A)
    (d : ∀ g : Diagram A, Def A (single D) (fun i => P (node g i))) :
    ∃ y : Obj A, ∀ z, mem z y ↔ mem z x ∧ P z := by
  obtain ⟨⟨g,j⟩,rfl⟩ := points x
  have s := (Def.edge A (Term.const g.rel) (arg D) (Term.const j)).and (d g)
  obtain ⟨y,h⟩ := box g s.close
  refine ⟨y,fun z => (h _).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨l,p⟩,rfl⟩
    exact ⟨mem_node.mpr ⟨i,l,rfl⟩,p⟩
  rintro ⟨l,p⟩
  obtain ⟨i,m,rfl⟩ := mem_elem.mp l
  exact ⟨i,⟨m,p⟩,rfl⟩

#print axioms separate

end OmegaY.PTO.Gap.SetTree
