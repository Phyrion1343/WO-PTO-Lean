import OneYTruth.WeakTR.Amenable

/-! Uniform local restrictions, also for sections of arbitrary classes. -/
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


abbrev LocalEnv (A : Numbers B) := Val N (Real A) (Code A)

variable {v : LocalEnv A}

noncomputable abbrev slots (v : LocalEnv A) := (Subtype.val ∘ v.ord : Pred A)
noncomputable abbrev digits (v : LocalEnv A) := num A ∘ v.num
noncomputable abbrev reals (v : LocalEnv A) := unbox A ∘ v.real

noncomputable def short (v : LocalEnv A) (n : ℕ) : Assign A :=
  fun j => if j < n then reals v j else omega A

def Includes (t : Obj A) (τ : Assign A) := ∀ j, mem (τ j) t ∧ IsReal (τ j)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem short_in (v : LocalEnv A) (n : ℕ) (j : ℕ) :
    L (short v n j) ∧ IsReal (short v n j) := by
  unfold short
  split
  · exact ⟨(v.real j).property,subset _ _⟩
  exact ⟨omega_L _,fun _ h => h⟩

theorem short_often (v : LocalEnv A) (n : ℕ) :
    Eventually (fun t => Includes t (short v n)) := by
  refine ((all_params s v.real n).and s (Often.param s (Relative.omega_hc A)).later).imp ?_
  intro t _ _ k j
  refine ⟨?_,(short_in v n j).2⟩
  unfold short
  split
  · exact k.1 j (by assumption)
  exact k.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem seed_num (m : Skolem.Seed M) (g : mem i (omega A)) : M i := by
  obtain ⟨n,rfl⟩ := (numbers _ _).mp g
  exact m.numbers _

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Includes.update (g : Includes t τ) (j : ℕ) (m : mem x t) (r : IsReal x) :
    Includes t (Function.update τ j x) := by
  intro l
  by_cases e : l = j
  · rw [e,update_self]; exact ⟨m,r⟩
  rw [update_of_ne e]; exact g _

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Includes.inside (g : Includes t τ) : ∀ j, members t (τ j) := fun j => (g j).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Includes.constructible (g : Includes t τ) (l : L t) (j : ℕ) : L (τ j) :=
  l.down (g j).1

theorem section_real (h : Am J) (l : L x) (r : IsReal x) :
    InnerSet A (fun n => J (num A n) x) := by
  obtain ⟨t,_,_,⟨K,d,a⟩,m⟩ := (h.local_def.and s (real_param s r l)).obtain_level s
  have p : Relative.Unary (fun z => K z x) := fun y => d y (.const l)
  obtain ⟨z,b,g⟩ := p.separate (omega_L A)
  exact ⟨z,b,fun n => (g _).trans ((and_iff_right (full A n)).trans
    (a _ _ (full A n) m r).symm)⟩

#print axioms section_real
end Inner

end OneY.WeakTR.Source
