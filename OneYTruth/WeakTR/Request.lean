import OneYTruth.WeakTR.LocalTruth

/-! Code finite assignments of both sorts and a variable history cutoff in one witness request. -/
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

theorem choose_slots {P : X → (ℕ → Obj A) → Prop} (n : ℕ)
    {σ : X → ℕ → Obj A} (e : ∀ j, Shown B Γ (fun x => σ x j))
    (d : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ ρ : Y → ℕ → Obj A, (∀ j, Shown B Δ (fun y => ρ y j)) →
        Defined B Δ (fun y => P (π y) (ρ y))) :
    Defined B Γ (fun x => ∃ ρ, (∀ j, n ≤ j → ρ j = σ x j) ∧ P x ρ) := by
  induction n generalizing X with
  | zero =>
    refine (d id ⟨fun h => h,fun h => h,fun h => h⟩ σ e).congr ?_
    intro x
    refine ⟨fun h => ⟨σ x,fun _ _ => rfl,h⟩,?_⟩
    rintro ⟨ρ,a,b⟩
    exact (show ρ = σ x from funext fun j => a _ (Nat.zero_le _)) ▸ b
  | succ n ih =>
    have m : Defined B Γ (fun x => ∃ v, ∃ ρ, (∀ j, n ≤ j → ρ j = update (σ x) n v j) ∧ P x ρ) := by
      refine exObj s ?_
      intro Y Δ π l v h
      refine ih (P := fun y => P (π y)) (σ := fun y => update (σ (π y)) n (v y)) ?_
        (fun _ t => d _ (l.trans t))
      intro j
      by_cases k : j = n
      · simp only [k,update_self]; exact h
      simp only [update_of_ne k]; exact (e j).comp (l.ground B)
    refine m.congr ?_
    intro x
    constructor
    · rintro ⟨v,ρ,u,q⟩
      exact ⟨ρ,fun j h => (u j (by omega)).trans (update_of_ne (by omega) _ _),q⟩
    rintro ⟨ρ,u,q⟩
    refine ⟨ρ n,ρ,?_,q⟩
    intro j h
    by_cases t : j = n
    · simp [t]
    rw [update_of_ne t]; exact u _ (by omega)


abbrev VariablePred (A : Numbers B) := Obj A → Pred A

def Varies (e : VariablePred A) :=
  ∀ (k : ℕ) {X : Type} {Γ : Ctx N R O X} {u v w : X → Obj A},
    Shown B Γ u → Shown B Γ v → Shown B Γ w →
      Defined B Γ (fun x => e (u x) k (v x) (w x))

def counter (e : VariablePred A) (j : ℕ) (φ : Form) (i y : Obj A) :=
  ∃ u, ∃ σ : Assign A, (∀ k, φ.width ≤ k → σ k = tag₀ A) ∧
    ∃ τ : Assign A, (∀ k, φ.width ≤ k → τ k = tag₀ A) ∧
      pair u (pair (pack σ φ.width) (pack τ φ.width)) = i ∧
      IsReal y ∧ ¬eval L (e u) σ (update τ j y) φ

theorem counter_def {e : VariablePred A} (d : Varies e) (j : ℕ) (h : Low φ) :
    Supported (counter e j φ) := by
  constructor
  · intro X Γ i y p q
    refine exObj s ?_
    intro Y Δ π k u t
    refine choose_slots s φ.width (σ:=fun _ _ => tag₀ A) (fun _ => Expr.const _ _) ?_
    intro Z Θ ρ l σ f
    refine choose_slots s φ.width (σ:=fun _ _ => tag₀ A) (fun _ => Expr.const _ _) ?_
    intro U H κ m τ g
    have z := q.comp ((k.trans (l.trans m)).ground B)
    have b := t.comp ((l.trans m).ground B)
    refine (Defined.arithmetic s ((b.pair (((pack_def f φ.width).comp (m.ground B)).pair
      (pack_def g φ.width))).eq (p.comp ((k.trans (l.trans m)).ground B)))).and ?_
    refine (Defined.arithmetic s (z.subset (.const _ (omega A)))).and
      (ambient s h (e:=fun x => e (u (ρ (κ x)))) (u:=σ ∘ κ)
        (v:=fun x => update (τ x) j (y (π (ρ (κ x)))))
        (fun i _ _ _ n => d i (b.comp (n.ground B))) (fun i => (f i).comp (m.ground B)) ?_).neg
    intro i
    by_cases a : i = j
    · simp only [a,update_self]; exact z
    simp only [update_of_ne a]; exact g _
  rintro i y l ⟨_,_,_,_,_,_,k,_⟩
  exact (Relative.omega_hc _).subset l k

#print axioms counter_def
end Inner

end OneY.WeakTR.Source
