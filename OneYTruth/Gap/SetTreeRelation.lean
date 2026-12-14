import OneYTruth.Gap.SetTreeDef

/-!
# Internal binary relations

The pairing function belongs to the arithmetic model. Each relation is
read off a real and each uniformly definable binary predicate has such a
code. In particular, products and composites of relations are available.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

def Edge (A : Arithmetic W D) (r : R D) (x y : N) :=
  r.val (A.raw.pair x y)

theorem pair_inj (A : Arithmetic W D) {x y a b : N}
    (e : A.raw.pair x y = A.raw.pair a b) : x = a ∧ y = b :=
  ⟨by simpa [A.raw.left_pair] using congrArg A.raw.left e,
   by simpa [A.raw.right_pair] using congrArg A.raw.right e⟩

theorem Def.left (A : Arithmetic W D) (p : Term Γ.num u) (q : Term Γ.num v) :
    Def A Γ (fun x => A.raw.left (u x) = v x) :=
  (Def.rel A Raw.fstIndex p q).congr fun _ => (A.raw.fst_graph _ _).trans eq_comm

theorem Def.right (A : Arithmetic W D) (p : Term Γ.num u) (q : Term Γ.num v) :
    Def A Γ (fun x => A.raw.right (u x) = v x) :=
  (Def.rel A Raw.sndIndex p q).congr fun _ => (A.raw.snd_graph _ _).trans eq_comm

theorem Def.succ (A : Arithmetic W D) (p : Term Γ.num u) (q : Term Γ.num v) :
    Def A Γ (fun x => A.raw.S (u x) = v x) :=
  (Def.rel A Raw.succIndex p q).congr fun _ => (A.raw.succ_graph _ _).trans eq_comm

theorem Def.pair (A : Arithmetic W D)
    (p : Term Γ.num u) (q : Term Γ.num v) (l : Term Γ.num w) :
    Def A Γ (fun x => A.raw.pair (u x) (v x) = w x) := by
  refine ((Def.left A l p).and (Def.right A l q)).congr fun x => ⟨?_,?_⟩
  · rintro ⟨h,k⟩
    rw [← h,← k,A.raw.pair_unpair]
  intro e
  rw [← e,A.raw.left_pair,A.raw.right_pair]
  exact ⟨rfl,rfl⟩

theorem Def.edge (A : Arithmetic W D)
    (h : Term Γ.real r) (p : Term Γ.num u) (q : Term Γ.num v) :
    Def A Γ (fun x => Edge A (r x) (u x) (v x)) := by
  have d : Def A Γ (fun x => ∃ y, A.raw.pair (u x) (v x) = y ∧ (r x).val y) := by
    refine SetTree.exN ?_
    intro Y Δ π m t a
    exact (Def.pair A (m.num p) (m.num q) a).and (Def.mem A a (m.real h))
  exact d.congr fun _ => by simp [Edge]

theorem Def.eqR (A : Arithmetic W D) (h : Term Γ.real r) (k : Term Γ.real s) :
    Def A Γ (fun x => r x = s x) := by
  have d : Def A Γ (fun x => ∀ y, (r x).val y ↔ (s x).val y) := by
    refine allN ?_
    intro Y Δ π m t a
    exact (Def.mem A a (m.real h)).iff (Def.mem A a (m.real k))
  exact d.congr fun _ =>
    ⟨fun t => Subtype.ext (funext fun y => propext (t y)),fun e _ => by rw [e]⟩

theorem encode {P : N → N → Prop}
    (d : ∀ {X : Type} {Γ : Ctx D X} (x y : X → N), Term Γ.num x → Term Γ.num y →
      Def A Γ (fun z => P (x z) (y z))) :
    ∃ r : R D, ∀ x y, Edge A r x y ↔ P x y := by
  have p : Def A (single D) (fun t => ∃ x y,
      A.raw.pair x y = t ∧ P x y) := by
    refine SetTree.exN ?_
    intro X Γ π m x h
    refine SetTree.exN ?_
    intro Y Δ ρ n y k
    exact (Def.pair A (n.num h) k ((m.trans n).num (arg _))).and (d _ _ (n.num h) k)
  refine ⟨⟨_,p.close⟩,fun x y => ?_⟩
  change (∃ u v, A.raw.pair u v = A.raw.pair x y ∧ P u v) ↔ P x y
  exact ⟨fun ⟨u,v,l,r⟩ => by obtain ⟨rfl,rfl⟩ := pair_inj A l; exact r,
    fun t => ⟨_,_,rfl,t⟩⟩

theorem Def.induct (A : Arithmetic W D) (h : Term Γ.real r) :
    Def A Γ (fun x => Induct D (Edge A (r x))) := by
  have p : Def A Γ (fun x => ∀ p : R D, (∀ i, (∀ j, Edge A (r x) j i → p.val j) →
      p.val i) → ∀ i, p.val i) := by
    refine allR ?_
    intro Y Δ π m p b
    refine Def.imp (allN ?_) (allN ?_)
    · intro Z Θ ρ n i a
      refine Def.imp (allN ?_) (Def.mem A a (n.real b))
      intro T Λ τ w j t
      exact (Def.edge A ((m.trans (n.trans w)).real h) t (w.num a)).imp
        (Def.mem A t ((n.trans w).real b))
    intro Z Θ ρ n i a
    exact Def.mem A a (n.real b)
  exact p.congr fun _ => ⟨fun e q d => e ⟨q,d⟩,fun e q => e q.val q.property⟩

theorem Arithmetic.nat_induct (A : Arithmetic W D) : Induct D (W lessIndex) := by
  letI : Nonempty N := ⟨A.raw.zero⟩
  exact A.model.ti

theorem Arithmetic.lt_succ (A : Arithmetic W D) (x : N) :
    W lessIndex x (A.raw.S x) :=
  Classical.byContradiction fun h => A.linear.irrefl _ ((A.succ x x).mp h)

theorem Arithmetic.succ_inj (A : Arithmetic W D) : Injective A.raw.S :=
  fun i j e => Readback.extensional (L := fun u v => W lessIndex v u)
    (by letI := A.linear; infer_instance) i j fun k =>
      (A.succ i k).symm.trans (e ▸ A.succ j k)

theorem Arithmetic.succ_ne (A : Arithmetic W D) (x : N) : A.raw.S x ≠ A.raw.zero :=
  fun e => A.zero x (e ▸ A.lt_succ x)

structure Diagram (A : Arithmetic W D) where
  rel : R D
  ind : Induct D (Edge A rel)

structure Point (A : Arithmetic W D) where
  graph : Diagram A
  root : N

def Link (g : Diagram A) := Edge A g.rel

def child (p : Point A) (x : N) : Point A := ⟨p.graph,x⟩

def Visible (Γ : Ctx D X) (p : X → Point A) :=
  Term Γ.real (fun x => (p x).graph.rel) ∧ Term Γ.num (fun x => (p x).root)

theorem Visible.const (Γ : Ctx D X) (x : Point A) :
    Visible Γ (fun _ => x) := ⟨Term.const _,Term.const _⟩

theorem Visible.comp {π : Y → X} {p : X → Point A} (t : Visible Γ p) (m : Map Δ Γ π) :
    Visible Δ (p ∘ π) := ⟨m.real t.1,m.num t.2⟩

theorem Visible.child {p : X → Point A} (t : Visible Γ p) (b : Term Γ.num u) :
    Visible Γ (fun x => SetTree.child (p x) (u x)) := ⟨t.1,b⟩

theorem Def.link {g : X → Diagram A}
    (h : Term Γ.real (fun x => (g x).rel)) (p : Term Γ.num u) (q : Term Γ.num v) :
    Def A Γ (fun x => Link (g x) (u x) (v x)) := Def.edge A h p q

#print axioms Def.induct
#print axioms encode

end OmegaY.PTO.Gap.SetTree
