import OneYTruth.WeakTR.WitnessHull

/-! Evaluate a scheme in a domain of real codes. Parameters in the third sort are interpreted by predicates on pointed graphs. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

def IsReal (x : Obj A) := ∀ y, mem y x → mem y (omega A)

def testObj (A : Numbers B) (t : ℕ) (x y : Obj A) :=
  ∃ i j, num A i = x ∧ num A j = y ∧ B.test t i j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem test_num (A : Numbers B) (t : ℕ) (i j : N) :
    testObj A t (num A i) (num A j) ↔ B.test t i j := by
  refine ⟨?_,fun h => ⟨i,j,rfl,rfl,h⟩⟩
  rintro ⟨i',j',l,r,h⟩
  exact (SetTree.injective A l) ▸ (SetTree.injective A r) ▸ h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Real.code (r : Real A) : IsReal (obj A r.val) := subset A r.val

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem IsReal.name (h : IsReal x) (l : L x) : ∃ r : Real A, obj A r.val = x := by
  obtain ⟨r,e⟩ := has_name (A:=A) (p:=fun i => mem (num A i) x) ⟨x,l,fun _ => Iff.rfl⟩
  refine ⟨r,SetTree.ext fun z => ?_⟩
  by_cases w : mem z (omega A)
  · obtain ⟨i,rfl⟩ := (numbers _ _).mp w
    exact (bits _ _ _).trans (Iff.of_eq (congrFun e i))
  exact iff_of_false (mt (subset _ _ _) w) (mt (h _) w)

theorem rel_test (A : Numbers B) (t : ℕ) : Relative.Binary (testObj A t) := by
  obtain ⟨r,l,h⟩ := test_graph s A t
  intro X Γ u v a b
  have w := Relative.Term.const (Γ:=Γ) (omega_L A)
  refine ((Relative.Def.mem a w).and ((Relative.Def.mem b w).and
    (Relative.Def.entry (.const l) a b))).congr fun z => ?_
  constructor
  · rintro ⟨m,n,k⟩
    obtain ⟨i,e⟩ := (numbers _ _).mp m
    obtain ⟨j,f⟩ := (numbers _ _).mp n
    exact ⟨i,j,e,f,(h i j).mp (by rw [e,f]; exact k)⟩
  rintro ⟨i,j,e,f,k⟩
  rw [← e,← f]
  exact ⟨full _ _,full _ _,(h _ _).mpr k⟩

theorem wide_test (A : Numbers B) (t : ℕ) : WRel (testObj A t) := by
  intro X Γ u v a b
  refine Defined.exN ?_
  intro Y Δ π m i h
  refine Defined.exN ?_
  intro Z Θ ρ n j k
  exact (Defined.arithmetic s (((Expr.num A (n.num h)).eq (a.comp ((m.trans n).ground B))).and
    ((Expr.num A k).eq (b.comp ((m.trans n).ground B))))).and
    (Defined.test t (n.num h) k) |>.congr fun _ => and_assoc

abbrev Pred (A : Numbers B) := ℕ → Obj A → Obj A → Prop
abbrev Assign (A : Numbers B) := ℕ → Obj A

def eval (M : Obj A → Prop) (E : Pred A) (σ τ : Assign A) : Form → Prop
  | .atom (.numEq u v) => σ u = σ v
  | .atom (.test t u v) => testObj A t (σ u) (σ v)
  | .atom (.mem i j) => mem (σ i) (τ j)
  | .atom (.call _ u v) => E (u 0) (σ (v.num 0)) (τ (v.real 0))
  | .imp p q => eval M E σ τ p → eval M E σ τ q
  | .all .num i p => ∀ y, mem y (omega A) → eval M E (update σ i y) τ p
  | .all .set j p => ∀ y, M y → IsReal y → eval M E σ (update τ j y) p
  | _ => False

#print axioms rel_test
end Inner

end OneY.WeakTR.Source
