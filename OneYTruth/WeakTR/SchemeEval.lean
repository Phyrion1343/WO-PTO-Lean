import OneYTruth.WeakTR.LocalEval

/-! Uniform definitions of satisfaction for the two real domains. Skolem parameters can vary together with the environment. -/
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

variable {E F : Pred A} {σ τ : Assign A}


def External (B : Structure N R O) {A : Numbers B} (Γ : Ctx N R O X) (e : X → Pred A) :=
  ∀ (k : ℕ) {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
    ∀ {u v : Y → Obj A}, Shown B Δ u → Shown B Δ v →
      Defined B Δ (fun y => e (π y) k (u y) (v y))

theorem ambient (h : Low φ) {e : X → Pred A} (d : External B Γ e)
    {u v : X → Assign A} (a : ∀ j, Shown B Γ (fun x => u x j))
    (b : ∀ j, Shown B Γ (fun x => v x j)) :
    Defined B Γ (fun x => eval L (e x) (u x) (v x) φ) := by
  induction h generalizing X with
  | bot => exact Defined.arithmetic s (SetTree.Def.falsehood A _)
  | equ i j => exact Defined.arithmetic s ((a i).eq (a j))
  | tst t i j => exact wide_test s A t (a i) (a j)
  | bit i j => exact Defined.arithmetic s ((a i).mem (b j))
  | occ k i j => exact d k id ⟨fun t => t,fun t => t,fun t => t⟩ (a i) (b j)
  | imp _ _ f g => exact (f d a b).imp (g d a b)
  | num i _ f =>
    simp only [eval]
    refine allObj s ?_
    intro Y Δ π m z l
    refine (Defined.arithmetic s (l.mem (.const _ _))).imp
      (f (e:=e ∘ π) (u:=fun y => update (u (π y)) i (z y)) (v:=v ∘ π)
        (fun k _ _ _ n => d k _ (m.trans n)) ?_ (fun j => (b j).comp (m.ground B)))
    intro j
    by_cases t : j = i
    · simp only [t,update_self]; exact l
    simp only [update_of_ne t]; exact (a j).comp (m.ground B)
  | real i _ f =>
    simp only [eval]
    refine allObj s ?_
    intro Y Δ π m z l
    refine (Defined.arithmetic s (class_def l)).imp
      ((Defined.arithmetic s (l.subset (.const _ (omega A)))).imp
        (f (e:=e ∘ π) (u:=u ∘ π) (v:=fun y => update (v (π y)) i (z y))
          (fun k _ _ _ n => d k _ (m.trans n)) (fun j => (a j).comp (m.ground B)) ?_))
    intro j
    by_cases t : j = i
    · simp only [t,update_self]; exact l
    simp only [update_of_ne t]; exact (b j).comp (m.ground B)

def Internal (G : Set (X → Obj A)) (e : X → Pred A) :=
  ∀ (k : ℕ) {Y : Type} {H : Set (Y → Obj A)} (π : Y → X), Relative.Map H G π →
    ∀ {u v : Y → Obj A}, Relative.Term H u → Relative.Term H v →
      Relative.Def H (fun y => e (π y) k (u y) (v y))

theorem bounded_eval (h : Low φ) {G : Set (X → Obj A)} {e : X → Pred A} (d : Internal G e)
    {u v : X → Assign A} (a : ∀ j, Relative.Term G (fun x => u x j))
    (b : ∀ j, Relative.Term G (fun x => v x j)) (lt : L t) :
    Relative.Def G (fun x => eval (fun z => mem z t) (e x) (u x) (v x) φ) := by
  induction h generalizing X with
  | bot =>
    have r := Relative.Def.eq (a 0) (a 0)
    exact r.neg.congr fun _ => iff_of_false (fun h => h rfl) id
  | equ i j => exact Relative.Def.eq (a i) (a j)
  | tst t i j => exact rel_test s A t (a i) (a j)
  | bit i j => exact Relative.Def.mem (a i) (b j)
  | occ k i j => exact d k id (fun _ l => l) (a i) (b j)
  | imp _ _ f g => exact (f d a b).imp (g d a b)
  | num i _ f =>
    simp only [eval]
    refine Relative.allMem (.const (omega_L A)) ?_
    intro Y Δ π m z l
    refine f (e:=e ∘ π) (u:=fun y => update (u (π y)) i (z y)) (v:=v ∘ π)
      (fun k _ _ _ n => d k _ (m.trans n)) ?_ (fun j => (b j).comp m)
    intro j
    by_cases r : j = i
    · simp only [r,update_self]; exact l
    simp only [update_of_ne r]; exact (a j).comp m
  | real i _ f =>
    simp only [eval]
    refine Relative.allMem (.const lt) ?_
    intro Y Δ π m z l
    refine (Relative.Def.subset l (.const (omega_L A))).imp
      (f (e:=e ∘ π) (u:=u ∘ π) (v:=fun y => update (v (π y)) i (z y))
        (fun k _ _ _ n => d k _ (m.trans n)) (fun j => (a j).comp m) ?_)
    intro j
    by_cases r : j = i
    · simp only [r,update_self]; exact l
    simp only [update_of_ne r]; exact (b j).comp m

#print axioms ambient
#print axioms bounded_eval
end Inner

end OneY.WeakTR.Source
