import OneYTruth.Gap.SetTreeDouble

/-!
# The readback background from the arithmetic model

No well-foundedness in the metatheory and no countable choice scheme
are required. The indices of the von Neumann integers and all represented
subclasses of omega are exactly those of the given model.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

theorem term {σ : X → ℕ → Obj A} (p : Readback.Term (Obj A))
    (h : ∀ i, Expr Γ (fun x => σ x i)) : Expr Γ (fun x => p.eval pair (σ x)) := by
  induction p with
  | var i => exact h i
  | param t => exact Expr.const Γ t
  | pair _ _ l r => exact l.pair r

theorem test {σ : X → ℕ → Obj A} (p : Readback.Test (Obj A))
    (h : ∀ i, Expr Γ (fun x => σ x i)) :
    Def A Γ (fun x => p.holds mem pair (σ x)) := by
  induction p generalizing X with
  | mem a b => exact (term a h).mem (term b h)
  | neg _ ih => exact (ih h).neg
  | and _ _ ih jh => exact (ih h).and (jh h)
  | someIn i a p ih =>
    refine exObj ?_
    intro Y Δ π m q v
    refine (v.expr.mem ((term a h).comp m)).and
      (ih (σ := fun y => update (σ (π y)) i (elem (q y))) ?_)
    intro j
    by_cases e : j = i
    · simp only [e,update_self]
      exact v.expr
    simp only [update_of_ne e]
    exact (h j).comp m

noncomputable def background (A : Arithmetic W D) : Readback.Background N where
  U := Obj A
  mem := mem
  pair := pair
  num := num A
  omega := omega A
  numbers := numbers A
  regular := regular
  separate x p :=
    Property.separate (P := fun z => p.holds mem pair (fun _ => z))
      (fun {_} {_} {z} t => test (σ := fun x _ => z x) p (fun _ => t)) x

theorem reals (A : Arithmetic W D) (P : N → Prop) :
    (background A).represents P ↔ D P := encodes A P

theorem source (A : Arithmetic W D) : ∀ P, D P → (background A).represents P :=
  fun P => (reals A P).mpr

theorem exists_background [Nonempty N] (m : ModelOf paBase W D) (f : Full W D) :
    ∃ b : Readback.Background N, (∀ P, b.represents P ↔ D P) ∧
      Injective b.num ∧ ∀ i j, b.mem (b.num i) (b.num j) ↔ W lessIndex i j := by
  obtain ⟨A⟩ := arithmetic m f
  exact ⟨background A,reals A,injective A,lt_num A⟩

#print axioms background
#print axioms exists_background

end OmegaY.PTO.Gap.SetTree
