import OneYTruth.Gap.SetTreeEnlarge

/-!
# Internal graphs, countability and choice

A bounded family of ordered pairs can be separated from a single
product bound. A pointed graph yields a partial listing; for nonempty
sets we extend this to a surjection. Least indices in the same pointed
graph also give choice for sets of nonempty sets.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

variable {x y z : Obj A} {f g h : X → Obj A}

theorem Expr.entry (a : Expr Γ f) (b : Expr Γ g) (c : Expr Γ h) :
    Def A Γ (fun t => Graph.Entry (V A) (f t) (g t) (h t)) :=
  ((b.pair c).mem a).congr fun _ => entry_iff.symm

def Relation (P : Obj A → Obj A → Prop) :=
  ∀ {X : Type} {Γ : Ctx D X} {f g : X → Obj A}, Expr Γ f → Expr Γ g →
    Def A Γ (fun t => P (f t) (g t))

theorem relation {P : Obj A → Obj A → Prop} (p : Relation P)
    (b : ∀ i j, P i j → mem i x ∧ mem j y) :
    ∃ z : Obj A, (∀ u, mem u z ↔ ∃ i j, P i j ∧ u = pair i j) ∧
      ∀ i j, Graph.Entry (V A) z i j ↔ P i j := by
  obtain ⟨t,m⟩ := product_bound x y
  have e : Property (fun z => ∃ i j, P i j ∧ z = pair i j) := by
    intro X Γ z l
    refine exObj ?_
    intro Y Δ π n i a
    refine exObj ?_
    intro Z Θ ρ o j d
    exact (p (a.expr.comp o) d.expr).and ((l.comp (n.trans o)).eq
      ((a.expr.comp o).pair d.expr))
  obtain ⟨z,k⟩ := e.separate t
  have r (u) : mem u z ↔ ∃ i j, P i j ∧ u = pair i j := by
    refine (k _).trans (and_iff_right_of_imp ?_)
    rintro ⟨i,j,h,rfl⟩
    exact m i j (b i j h).1 (b i j h).2
  refine ⟨z,r,fun i j => entry_iff.trans ((r _).trans ⟨?_,fun h => ⟨i,j,h,rfl⟩⟩)⟩
  rintro ⟨u,v,h,s⟩
  obtain ⟨rfl,rfl⟩ := (pair_iff.mpr s).injective (pair_iff.mpr rfl)
  exact h

theorem function {P : Obj A → Obj A → Prop} (p : Relation P)
    (b : ∀ i j, P i j → mem i x ∧ mem j y)
    (t : ∀ i, mem i x → ∃ j, P i j)
    (s : ∀ i j k, P i j → P i k → j = k) :
    ∃ z : Obj A, Graph.OnDomain (V A) z x ∧ ∀ i j, Graph.Entry (V A) z i j ↔ P i j := by
  obtain ⟨z,h,r⟩ := relation p b
  refine ⟨z,⟨?_,?_⟩,r⟩
  · intro u l
    obtain ⟨i,j,m,e⟩ := (h _).mp l
    exact ⟨i,j,(b _ _ m).1,pair_iff.mpr e⟩
  intro i m
  obtain ⟨j,u⟩ := t _ m
  exact ⟨j,(r _ _).mpr u,fun k l => s _ _ _ ((r _ _).mp l) u⟩

theorem surjects (x : Obj A) (n : ∃ y, mem y x) :
    ∃ f, Graph.Surj (V A) f (omega A) x := by
  obtain ⟨⟨g,j⟩,rfl⟩ := points x
  obtain ⟨y,h⟩ := n
  let P (u v : Obj A) := ∃ i, u = num A i ∧
    ((Link g i j ∧ v = node g i) ∨ (¬Link g i j ∧ v = y))
  have p : Relation P := by
    intro X Γ a b l k
    refine exN ?_
    intro Y Δ π m i t
    have d := Def.edge A (Term.const g.rel) t (Term.const j)
    exact ((l.comp m).eq (Expr.num A t)).and
      ((d.and ((k.comp m).eq (node_def Δ g i t).expr)).or
        (d.neg.and ((k.comp m).eq (Expr.const _ y))))
  have b (u v) (m : P u v) : mem u (omega A) ∧ mem v (node g j) := by
    obtain ⟨i,rfl,e⟩ := m
    refine ⟨(numbers A _).mpr ⟨_,rfl⟩,?_⟩
    rcases e with ⟨t,rfl⟩|⟨_,rfl⟩
    · exact mem_node.mpr ⟨_,t,rfl⟩
    exact h
  have t (u) (m : mem u (omega A)) : ∃ v, P u v := by
    obtain ⟨i,rfl⟩ := (numbers A _).mp m
    by_cases l : Link g i j
    · exact ⟨_,i,rfl,.inl ⟨l,rfl⟩⟩
    exact ⟨_,i,rfl,.inr ⟨l,rfl⟩⟩
  have s (u v w) (e : P u v) (f : P u w) : v = w := by
    obtain ⟨i,rfl,a⟩ := e
    obtain ⟨k,r,q⟩ := f
    obtain rfl := injective A r
    grind
  obtain ⟨f,k,r⟩ := function p b t s
  refine ⟨f,k,fun v => ⟨fun m => ?_,fun ⟨u,e⟩ => (b _ _ ((r _ _).mp e)).2⟩⟩
  obtain ⟨i,l,rfl⟩ := mem_elem.mp m
  exact ⟨_,(r _ _).mpr ⟨i,rfl,.inl ⟨l,rfl⟩⟩⟩

theorem hc (A : Arithmetic W D) : Graph.HC (V A) := by
  intro w k
  change w = omega A at k
  subst w
  exact surjects

def First (g : Diagram A) (i : N) (x : Obj A) :=
  mem (node g i) x ∧ ∀ j, W lessIndex j i → ¬mem (node g j) x

theorem first (g : Diagram A) (x : Obj A) (p : ∃ i, mem (node g i) x) :
    ∃ i, First g i x := by
  letI : Nonempty N := ⟨A.raw.zero⟩
  have h := ((node_def _ g _ (arg D)).expr.mem (Expr.const _ x)).close
  exact Readback.minima A.model A.nat_induct _ h p

theorem first_unique {g : Diagram A} {i j : N} (p : First g i x) (q : First g j x) : i = j :=
  A.linear.trichotomous i j (fun l => q.2 i l p.1) (fun l => p.2 j l q.1)

theorem first_def (g : Diagram A) (p : Term Γ.num u) (q : Expr Γ f) :
    Def A Γ (fun x => First g (u x) (f x)) := by
  refine ((node_def _ g _ p).expr.mem q).and (allN ?_)
  intro Y Δ π m j b
  exact (Def.rel A lessIndex b (m.num p)).imp
    ((node_def _ g _ b).expr.mem (q.comp m)).neg

theorem choice (A : Arithmetic W D) : Graph.Choice (V A) := by
  intro a e
  obtain ⟨⟨g,l⟩,rfl⟩ := points a
  let P (x y : Obj A) := mem x (node g l) ∧ ∃ i, First g i x ∧ node g i = y
  have p : Relation P := by
    intro X Γ a b w v
    refine (w.mem (Expr.const _ _)).and (exN ?_)
    intro Y Δ π m i h
    exact (first_def g h (w.comp m)).and ((node_def _ g _ h).expr.eq (v.comp m))
  obtain ⟨t,k⟩ := cover g
  have b (x y) (m : P x y) : mem x (node g l) ∧ mem y t :=
    ⟨m.1,(k _).mpr (by obtain ⟨i,_,r⟩ := m.2; exact ⟨i,r⟩)⟩
  have u (x) (m : mem x (node g l)) : ∃ y, P x y := by
    obtain ⟨j,h,rfl⟩ := mem_node.mp m
    obtain ⟨y,s⟩ := e _ m
    obtain ⟨i,_,rfl⟩ := mem_node.mp s
    obtain ⟨w,v⟩ := first g _ ⟨i,s⟩
    exact ⟨_,m,w,v,rfl⟩
  have s (x y z) (h : P x y) (k : P x z) : y = z := by
    obtain ⟨i,m,rfl⟩ := h.2
    obtain ⟨j,n,rfl⟩ := k.2
    exact congrArg _ (first_unique m n)
  obtain ⟨f,d,h⟩ := function p b u s
  refine ⟨f,d,fun x y m => ?_⟩
  obtain ⟨i,q,rfl⟩ := ((h x y).mp m).2
  exact q.1

#print axioms hc
#print axioms choice

end OmegaY.PTO.Gap.SetTree
