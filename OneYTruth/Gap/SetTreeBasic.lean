import OneYTruth.Gap.SetTreeBackground
import OneYTruth.Gap.Head

/-!
# Basic set axioms and transitive closure

In the original second-order domain the separation tests may use
unbounded quantifiers over sets. Every graph of a pointed presentation
gives a transitive bound, permitting separation of the least closure.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

noncomputable def V (A : Arithmetic W D) (i : ℕ) (x y : Obj A) : Prop :=
  match i with
  | 0 => mem x y
  | 1 => mem x (omega A)
  | 7 => x = omega A
  | _ => False

theorem least (A : Arithmetic W D) : Head.Omega (V A) (omega A) := by
  constructor
  · refine ⟨⟨_, (numbers A _).mpr ⟨_,rfl⟩,zero A⟩,?_⟩
    intro x h
    obtain ⟨i,rfl⟩ := (numbers A _).mp h
    exact ⟨_,(numbers A _).mpr ⟨_,rfl⟩,successor A i⟩
  intro a h x l
  obtain ⟨i,rfl⟩ := (numbers A _).mp l
  apply A.nat_induct _ (to_real a) _ i
  intro j t
  rcases A.pred j with rfl|⟨k,rfl⟩
  · obtain ⟨u,m,e⟩ := h.1
    have q : num A A.raw.zero = u := ext fun _ => iff_of_false (zero A _) (e _)
    exact q.symm ▸ m
  obtain ⟨u,m,e⟩ := h.2 _ (t k (A.lt_succ k))
  have q : num A (A.raw.S k) = u := ext fun _ => (successor A k _).trans (e _).symm
  exact q.symm ▸ m

theorem matrix {p : Formula} {small : Bool} (m : Matrix small p)
    {σ : X → ℕ → Obj A} (ζ : ℕ → Obj A → Prop)
    (d : ∀ i, Expr Γ (fun x => σ x i)) :
    Def A Γ (fun x => p.Real (V A) (fun _ => True) (σ x) ζ) := by
  induction m generalizing X with
  | eq i j => exact (d i).eq (d j)
  | mem i j => exact (d i).mem (d j)
  | neg _ ih => exact (ih d).neg
  | both _ _ ih jh => exact (ih d).and (jh d)
  | exists' i _ _ ih =>
    refine exObj ?_
    intro Y Δ π k q v
    refine ih (σ := fun y => update (σ (π y)) i (elem (q y))) ?_
    intro j
    by_cases e : j = i
    · simp only [e,update_self]
      exact v.expr
    simp only [update_of_ne e]
    exact (d j).comp k
  | bd i j ne _ ih =>
    simp only [bounded,Real,bel,update_self,update_of_ne ne.symm]
    refine exObj ?_
    intro Y Δ π k q v
    refine (v.expr.mem ((d j).comp k)).and
      (ih (σ := fun y => update (σ (π y)) i (elem (q y))) ?_)
    intro l
    by_cases e : l = i
    · simp only [e,update_self]
      exact v.expr
    simp only [update_of_ne e]
    exact (d l).comp k

theorem matrix_separate {p : Formula} {small : Bool} (m : Matrix small p)
    (σ : ℕ → Obj A) (ζ : ℕ → Obj A → Prop) :
    ∃ y, ∀ x, mem x y ↔ mem x (σ 1) ∧ p.Real (V A) (fun _ => True) (update σ 0 x) ζ := by
  refine Property.separate (P := fun x => p.Real (V A) (fun _ => True) (update σ 0 x) ζ) ?_ _
  intro X Γ z t
  refine matrix m (σ := fun x => update σ 0 (z x)) ζ ?_
  intro i
  by_cases e : i = 0
  · simp only [e,update_self]
    exact t
  simp only [update_of_ne e]
  exact Expr.const _ _

theorem trans_bound (x : Obj A) :
    ∃ y : Obj A, mem x y ∧ Head.Trans (V A) y := by
  obtain ⟨⟨g,i⟩,rfl⟩ := points x
  obtain ⟨y,k⟩ := cover g
  refine ⟨y,(k _).mpr ⟨i,rfl⟩,?_⟩
  intro z m w n
  obtain ⟨j,rfl⟩ := (k z).mp m
  obtain ⟨u,_,rfl⟩ := mem_node.mp n
  exact (k _).mpr ⟨u,rfl⟩

theorem union (x : Obj A) :
    ∃ y : Obj A, ∀ z, mem z y ↔ ∃ u, mem u x ∧ mem z u := by
  obtain ⟨t,b,s⟩ := trans_bound x
  have p : Property (fun z => ∃ u, mem u x ∧ mem z u) := by
    intro X Γ z l
    refine exObj ?_
    intro Y Δ π m q v
    exact (v.expr.mem (Expr.const _ x)).and ((l.comp m).mem v.expr)
  obtain ⟨y,h⟩ := p.separate t
  exact ⟨y,fun z => (h z).trans (and_iff_right_of_imp
    (fun ⟨u,l,r⟩ => s u (s x b u l) z r))⟩

theorem basic (A : Arithmetic W D) (small : Bool) (p : Formula) (m : Basic small p) :
    Valid (V A) (fun _ => True) p := by
  intro σ ζ _
  cases m with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact ext
  | empty =>
    simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    exact ⟨_,zero A⟩
  | pair =>
    simp (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,
      update_self,update_of_ne]
    exact double_exists _ _
  | union =>
    simp (disch := decide) only [unionAx,bounded,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact union _
  | infinity =>
    exact ⟨omega A,(Head.inductive_real 0 (by decide) (by decide)).mpr
      (by rw [update_self]; exact (least A).1)⟩
  | reg =>
    simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne]
    exact regular _
  | sep m f => exact (real_select f).mpr (matrix_separate m σ ζ)

theorem double_iff {x y z : Obj A} : Graph.Double (V A) z x y ↔ z = double x y :=
  ⟨fun h => ext fun t => (h _).trans (mem_double x y t).symm,
    fun e => e.symm ▸ mem_double x y⟩

theorem pair_iff {x y z : Obj A} : Graph.Pair (V A) z x y ↔ z = pair x y := by
  unfold Graph.Pair
  simp only [double_iff,pair]
  exact ⟨fun ⟨_,_,rfl,rfl,k⟩ => k,fun k => ⟨_,_,rfl,rfl,k⟩⟩

theorem entry_iff {x y z : Obj A} : Graph.Entry (V A) z x y ↔ mem (pair x y) z := by
  unfold Graph.Entry
  simp only [pair_iff,exists_eq_right]
  rfl

#print axioms basic

theorem Expr.transitive {x : X → Obj A} (p : Expr Γ x) :
    Def A Γ (fun u => Head.Trans (V A) (x u)) := by
  refine allObj ?_
  intro Y Δ π m q v
  refine (v.expr.mem (p.comp m)).imp (allObj ?_)
  intro Z Θ ρ n r s
  exact (s.expr.mem (v.expr.comp n)).imp (s.expr.mem (p.comp (m.trans n)))

theorem Expr.ordinal {x : X → Obj A} (p : Expr Γ x) :
    Def A Γ (fun u => Head.Ord (V A) (x u)) := by
  refine p.transitive.and (allObj ?_)
  intro Y Δ π m q v
  exact (v.expr.mem (p.comp m)).imp v.expr.transitive

theorem trans_closure (x : Obj A) : ∃ y : Obj A, mem x y ∧ Head.Trans (V A) y ∧
    ∀ z, mem x z → Head.Trans (V A) z → ∀ u, mem u y → mem u z := by
  obtain ⟨t,b,s⟩ := trans_bound x
  have p : Property (fun y => ∀ z, mem x z → Head.Trans (V A) z → mem y z) := by
    intro X Γ y h
    refine allObj ?_
    intro Y Δ π m z l
    exact ((Expr.const _ x).mem l.expr).imp
      (l.expr.transitive.imp ((h.comp m).mem l.expr))
  obtain ⟨y,h⟩ := p.separate t
  refine ⟨y,(h _).mpr ⟨b,fun _ k _ => k⟩,?_,fun z a c u e => ((h u).mp e).2 z a c⟩
  intro u e v f
  obtain ⟨k,j⟩ := (h _).mp e
  exact (h _).mpr ⟨s _ k _ f,fun z a c => c _ (j z a c) _ f⟩

#print axioms trans_closure

end OmegaY.PTO.Gap.SetTree
