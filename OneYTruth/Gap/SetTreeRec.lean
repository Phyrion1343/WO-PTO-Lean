import OneYTruth.Gap.SetTreeDescent

/-!
# Recursion along strict descent with bounded outputs

Each section of the unknown relation is contained in a fixed set.
A local solution through a point is required to solve the equations
only on the downward cone of that point. It need not have a prescribed
value elsewhere. Comprehension joins these solutions without choosing
a family of codes.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

variable {x y z a b f n : Obj A} {p q : X → Obj A}

theorem strict (x : Obj A) : ¬ Below x x := by
  have t : Property (fun y : Obj A => ¬ Below y y) := fun a => (a.below a).neg
  refine Property.strong (P := fun y : Obj A => ¬ Below y y) t ?_ x
  intro u h l
  exact h _ l l

def Reach (x y : Obj A) := Below x y ∨ x = y

theorem Expr.reach (a : Expr Γ p) (b : Expr Γ q) : Def A Γ (fun x => Reach (p x) (q x)) :=
  (a.below b).or (a.eq b)

theorem Reach.down {x y z : Obj A} (h : Reach x y) (l : Below z x) : Below z y := by
  rcases h with h|rfl
  · exact l.trans h
  exact l

structure Rule (A : Arithmetic W D) where
  apply : Obj A → Obj A → Obj A → Prop
  definable : ∀ {X : Type} {Γ : Ctx D X} {t x y : X → Obj A},
    Expr Γ t → Expr Γ x → Expr Γ y → Def A Γ (fun z => apply (t z) (x z) (y z))
  support : Obj A
  values : Obj A
  bounded : ∀ {t x y}, apply t x y → mem x support ∧ mem y values
  locality : ∀ {t s x}, (∀ z, Below z x → ∀ y,
    Graph.Entry (V A) t z y ↔ Graph.Entry (V A) s z y) → ∀ y, apply t x y ↔ apply s x y

namespace Rule

variable (R : Rule A) {i j t s : Obj A}

def Local (i t : Obj A) := ∀ x, Reach x i → ∀ y,
  Graph.Entry (V A) t x y ↔ R.apply t x y

theorem local_def (a : Expr Γ p) (b : Expr Γ q) :
    Def A Γ (fun z => R.Local (p z) (q z)) := by
  refine allObj ?_
  intro Y Δ π m x k
  refine (k.expr.reach (a.comp m)).imp (allObj ?_)
  intro Z Θ ρ n y l
  let h := b.comp (m.trans n)
  exact (h.entry (k.expr.comp n) l.expr).iff (R.definable h (k.expr.comp n) l.expr)

theorem agree (p : R.Local i t) (q : R.Local j s) :
    ∀ x, Reach x i → Reach x j → ∀ y, Graph.Entry (V A) t x y ↔ Graph.Entry (V A) s x y := by
  let P (x : Obj A) := Reach x i → Reach x j → ∀ y,
    Graph.Entry (V A) t x y ↔ Graph.Entry (V A) s x y
  have d : Property P := by
    intro X Γ x k
    refine (k.reach (Expr.const _ i)).imp ((k.reach (Expr.const _ j)).imp (allObj ?_))
    intro Y Δ π m y l
    exact ((Expr.const _ t).entry (k.comp m) l.expr).iff
      ((Expr.const _ s).entry (k.comp m) l.expr)
  refine Property.strong (P := P) d ?_
  intro x h a b y
  rw [p _ a,q _ b]
  exact R.locality (fun z l => h _ l (.inl (a.down l)) (.inl (b.down l))) y

def Yes (x y : Obj A) := ∃ t, R.Local x t ∧ Graph.Entry (V A) t x y

theorem yes_def (a : Expr Γ p) (b : Expr Γ q) :
    Def A Γ (fun z => R.Yes (p z) (q z)) := by
  refine exObj ?_
  intro Y Δ π m t l
  exact (R.local_def (a.comp m) l.expr).and (l.expr.entry (a.comp m) (b.comp m))

theorem yes_eq (p : R.Local i t) (h : Reach x i) :
    R.Yes x y ↔ Graph.Entry (V A) t x y := by
  refine ⟨fun ⟨s,l,e⟩ => (R.agree l p _ (.inr rfl) h _).mp e,
    fun e => ⟨t,?_,e⟩⟩
  intro z l
  rcases l with w|rfl
  · exact p _ (.inl (h.down w))
  exact p _ h

theorem assembled :
    ∃ t, Graph.Clean (V A) t R.support ∧ ∀ x y, Graph.Entry (V A) t x y ↔ R.Yes x y := by
  have b (x y) (h : R.Yes x y) : mem x R.support ∧ mem y R.values := by
    obtain ⟨t,l,e⟩ := h
    exact R.bounded ((l _ (.inr rfl) _).mp e)
  obtain ⟨t,l,e⟩ := relation (P := R.Yes) (fun a b => R.yes_def a b) b
  refine ⟨t,?_,e⟩
  intro z h
  obtain ⟨x,y,p,k⟩ := (l _).mp h
  exact ⟨_,_,(b _ _ p).1,pair_iff.mpr k⟩

theorem unique_eq (p : R.Local i t) (k : ∀ z, Below z i → ∀ y,
    Graph.Entry (V A) s z y ↔ R.Yes z y) (y : Obj A) :
    R.Yes i y ↔ R.apply s i y := by
  rw [R.yes_eq p (.inr rfl),p _ (.inr rfl)]
  exact R.locality (fun z l u => (R.yes_eq p (.inl l)).symm.trans (k z l u).symm) y

theorem exists_local : ∀ i, ∃ t, R.Local i t := by
  have d : Property (fun i => ∃ t, R.Local i t) := by
    intro X Γ i a
    refine exObj ?_
    intro Y Δ π m t b
    exact R.local_def (a.comp m) b.expr
  obtain ⟨s,_,e⟩ := R.assembled
  refine Property.strong (P := fun i => ∃ t, R.Local i t) d ?_
  intro i h
  let P (x y : Obj A) := R.Yes x y ∧ x ≠ i ∨ x = i ∧ R.apply s i y
  have r : Relation P := fun a b =>
    ((R.yes_def a b).and (a.eq (Expr.const _ i)).neg).or
      ((a.eq (Expr.const _ i)).and (R.definable (Expr.const _ s) (Expr.const _ i) b))
  have bd (x y) (t : P x y) : mem x R.support ∧ mem y R.values := by
    rcases t with ⟨⟨t,l,q⟩,_⟩|⟨rfl,k⟩
    · exact R.bounded ((l _ (.inr rfl) _).mp q)
    exact R.bounded k
  obtain ⟨t,_,f⟩ := relation (P := P) r bd
  have prev (z) (l : Below z i) (y) : Graph.Entry (V A) t z y ↔ R.Yes z y := by
    have n : z ≠ i := by rintro rfl; exact strict _ l
    rw [f]
    simp [P,n]
  refine ⟨t,fun x a y => ?_⟩
  rcases a with l|rfl
  · obtain ⟨u,k⟩ := h x l
    exact (prev x l y).trans (R.unique_eq k (fun z w => prev _ (w.trans l)) y)
  rw [f]
  have eq : R.apply t x y ↔ R.apply s x y :=
    R.locality (fun z l u => (prev z l u).trans (e z u).symm) y
  simp [P,eq]

theorem solve :
    ∃ t, Graph.Clean (V A) t R.support ∧ ∀ x y, Graph.Entry (V A) t x y ↔ R.apply t x y := by
  obtain ⟨s,k,e⟩ := R.assembled
  refine ⟨s,k,fun x y => (e x y).trans ?_⟩
  obtain ⟨t,l⟩ := R.exists_local x
  exact R.unique_eq l (fun z _ => e z) y

end Rule

#print axioms Rule.solve

end OmegaY.PTO.Gap.SetTree
