import OneYTruth.WeakTR.Agreement

/-! Classes with uniformly definable restrictions to sufficiently closed real domains. The closure condition can depend on the class. -/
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


def members (t : Obj A) := fun x => mem x t

def Eventually (P : Obj A → Prop) :=
  Often (fun M => ∀ t, L t → M = members t → P t)

structure Am (J : Obj A → Obj A → Prop) : Prop where
  wide : WRel J
  local_def : Eventually (fun t => ∃ K, Relative.Binary K ∧ Agrees (members t) J K)

abbrev Code (A : Numbers B) := {J : Obj A → Obj A → Prop // Am J}

noncomputable abbrev universeOf (A : Numbers B) := frame A (interpret (@Subtype.val _ (@Am N R O B A)))

variable {U T : Obj A → Prop}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Eventually.imp (p : Eventually U)
    (k : ∀ t, L t → Skolem.Seed (members t) → U t → T t) : Eventually T := by
  refine Often.imp p ?_
  rintro _ a _ h t l rfl
  exact k t l a (h _ l rfl)

theorem Eventually.and (p : Eventually U) (q : Eventually T) :
    Eventually (fun t => U t ∧ T t) := by
  exact (Often.and s p q).imp fun _ _ _ h t l e => ⟨h.1 t l e,h.2 t l e⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Often.later {P : (Obj A → Prop) → Prop} (p : Often P) :
    Eventually (fun t => P (members t)) := p.imp (fun _ _ _ h _ _ e => Eq.mp (congrArg P e) h)

theorem Eventually.obtain_level (p : Eventually U) :
    ∃ t, L t ∧ Skolem.Seed (members t) ∧ U t := by
  obtain ⟨t,l,h,_,m⟩ := Often.realize s p
  exact ⟨t,l,m,h _ l rfl⟩

omit [Nonempty N] [Nonempty R] in
theorem rel_am (d : WRel J) (l : Relative.Binary J) : Am J :=
  ⟨d,Often.base s (fun _ _ _ _ _ _ => ⟨J,l,fun _ _ _ _ _ => Iff.rfl⟩)⟩

omit [Nonempty N] [Nonempty R] in
theorem empty_code (A : Numbers B) : Am (fun _ _ : Obj A => False) := by
  refine rel_am s (fun _ _ => Defined.arithmetic s (SetTree.Def.falsehood A _)) ?_
  intro X Γ x y l _
  exact (Relative.Def.eq l l).neg.congr fun _ => iff_of_false (fun h => h rfl) id

omit [Nonempty N] [Nonempty R] in
theorem real_param {x : Obj A} (r : IsReal x) (l : L x) :
    Eventually (fun t => mem x t) := (Often.param s ((Relative.omega_hc _).subset l r)).later

theorem all_params (v : ℕ → Real A) (n : ℕ) :
    Eventually (fun t => ∀ i, i < n → mem (unbox A (v i)) t) := by
  induction n with
  | zero => exact Often.base s fun _ _ _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n h =>
    refine (h.and s (real_param s (subset _ _) (v n).property)).imp ?_
    intro t _ _ q i l
    rcases (Nat.lt_succ_iff.mp l).lt_or_eq with r|rfl
    · exact q.1 _ r
    exact q.2

theorem class_params (d : ∀ j, Am (E j)) (n : ℕ) :
    Eventually (fun t => ∃ F : Pred A, (∀ j, Relative.Binary (F j)) ∧
      ∀ j, j < n → Agrees (members t) (E j) (F j)) := by
  induction n with
  | zero =>
    refine Often.base s ?_
    intro M _ _ _ _ _
    refine ⟨fun _ i j => i = j,fun _ _ _ _ _ a b => Relative.Def.eq a b,?_⟩
    exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n h =>
    refine (h.and s (d n).local_def).imp ?_
    rintro t _ _ ⟨⟨F,a,b⟩,K,u,v⟩
    refine ⟨update F n K,?_,?_⟩
    · intro i
      by_cases l : i = n
      · rw [l,update_self]; exact u
      rw [update_of_ne l]; exact a _
    intro i l
    rcases (Nat.lt_succ_iff.mp l).lt_or_eq with r|rfl
    · rw [update_of_ne r.ne]; exact b _ r
    rwa [update_self]

#print axioms class_params
end Inner

end OneY.WeakTR.Source
