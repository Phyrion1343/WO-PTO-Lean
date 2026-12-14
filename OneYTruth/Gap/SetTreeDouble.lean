import OneYTruth.Gap.SetTreeQuant

/-!
# Combining diagrams

Two internally well-founded relations are put side by side using
disjoint tags. Their disjoint sum is internally well-founded, including
the isolated unused indices. This gives unordered and ordered pairs.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

variable {g h : Diagram A} {f j : X → Obj A}

def Side (g : Diagram A) (tag i j : N) :=
  ∃ x y, A.raw.pair tag x = i ∧ A.raw.pair tag y = j ∧ Link g x y

theorem def_side (g : Diagram A) (tag : N) (a : Term Γ.num u) (b : Term Γ.num v) :
    Def A Γ (fun z => Side g tag (u z) (v z)) := by
  refine exN ?_
  intro Y Δ π m x l
  refine exN ?_
  intro Z Θ ρ n y k
  exact (Def.pair A (Term.const _) (n.num l) ((m.trans n).num a)).and
    ((Def.pair A (Term.const _) k ((m.trans n).num b)).and
      (Def.edge A (Term.const g.rel) (n.num l) k))

theorem side_node {tag i j : N} :
    Side g tag i (A.raw.pair tag j) ↔
      ∃ x, Link g x j ∧ A.raw.pair tag x = i := by
  constructor
  · rintro ⟨x,y,l,k,t⟩
    obtain rfl := (pair_inj A k).2
    exact ⟨x,t,l⟩
  rintro ⟨x,t,l⟩
  exact ⟨x,j,l,rfl,t⟩

theorem side_false {tag tag' i j : N} (n : tag ≠ tag') :
    ¬Side g tag i (A.raw.pair tag' j) :=
  fun ⟨_,_,_,k,_⟩ => n (pair_inj A k).1

theorem side_induct {c : R D} {tag : N}
    (e : ∀ i j, Edge A c i (A.raw.pair tag j) ↔ Side g tag i (A.raw.pair tag j))
    {P : N → Prop} (p : D P) (s : ∀ x, (∀ y, Edge A c y x → P y) → P x) (i : N) :
    P (A.raw.pair tag i) := by
  have t := pull (A := A) (f := A.raw.pair tag)
    (fun a b => Def.pair A (Term.const _) a b) p
  apply g.ind _ t _ i
  intro j l
  apply s
  intro v m
  obtain ⟨x,k,rfl⟩ := side_node.mp ((e _ _).mp m)
  exact l _ k

theorem combine (g h : Diagram A) {s t : N} (n : s ≠ t) :
    ∃ k : Diagram A, (∀ i, node g i = node k (A.raw.pair s i)) ∧
      ∀ i, node h i = node k (A.raw.pair t i) := by
  obtain ⟨r,e⟩ := encode (A := A) (P := fun i j => Side g s i j ∨ Side h t i j)
    (fun _ _ a b => (def_side g s a b).or (def_side h t a b))
  have left (i j) : Edge A r i (A.raw.pair s j) ↔ Side g s i (A.raw.pair s j) :=
    (e _ _).trans (or_iff_left (side_false n.symm))
  have right (i j) : Edge A r i (A.raw.pair t j) ↔ Side h t i (A.raw.pair t j) :=
    (e _ _).trans (or_iff_right (side_false n))
  have d : Induct D (Edge A r) := by
    intro P p b i
    apply b
    intro j u
    rcases (e _ _).mp u with ⟨x,_,rfl,_⟩|⟨x,_,rfl,_⟩
    · exact side_induct left p b _
    exact side_induct right p b _
  refine ⟨⟨r,d⟩,?_,?_⟩
  · exact node_map (A.raw.pair s) (fun a b => Def.pair A (Term.const _) a b)
      (fun i j => (left j i).trans side_node)
  exact node_map (A.raw.pair t) (fun a b => Def.pair A (Term.const _) a b)
    (fun i j => (right j i).trans side_node)

theorem double_exists (x y : Obj A) :
    ∃ d : Obj A, ∀ z, mem z d ↔ z = x ∨ z = y := by
  obtain ⟨⟨g,i⟩,rfl⟩ := points x
  obtain ⟨⟨h,j⟩,rfl⟩ := points y
  obtain ⟨k,l,r⟩ := combine g h (A.succ_ne A.raw.zero)
  let x := A.raw.pair (A.raw.S A.raw.zero) i
  let y := A.raw.pair A.raw.zero j
  have s := (Def.eq A (arg D) (Term.const x)).or (Def.eq A (arg D) (Term.const y))
  obtain ⟨d,p⟩ := box k s.close
  refine ⟨d,fun z => (p z).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,h,rfl⟩
    change a = x ∨ a = y at h
    rcases h with rfl|rfl
    · exact .inl (l _).symm
    exact .inr (r _).symm
  rintro (rfl|rfl)
  · exact ⟨x,.inl rfl,(l _).symm⟩
  exact ⟨y,.inr rfl,(r _).symm⟩

noncomputable def double (x y : Obj A) := (double_exists x y).choose

noncomputable def pair (x y : Obj A) := double (double x x) (double x y)

theorem mem_double (x y z : Obj A) : mem z (double x y) ↔ z = x ∨ z = y :=
  (double_exists x y).choose_spec z

theorem Expr.double (p : Expr Γ f) (q : Expr Γ j) :
    Expr Γ (fun x => SetTree.double (f x) (j x)) := by
  refine Expr.by_members ?_
  intro Y Δ π m z v
  exact ((v.eq (p.comp m)).or (v.eq (q.comp m))).congr fun _ => (mem_double _ _ _).symm

theorem Expr.pair (p : Expr Γ f) (q : Expr Γ j) :
    Expr Γ (fun x => SetTree.pair (f x) (j x)) := (p.double p).double (p.double q)

#print axioms pair
#print axioms Expr.pair

end OmegaY.PTO.Gap.SetTree
