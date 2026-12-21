import OneYTruth.WeakTR.Request

/-! Reflection for formulas with external predicates, uniform in all numerical cutoffs and local real parameters. -/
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


variable {e : VariablePred A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem update_in (a : ∀ i, M (σ i)) (j : ℕ) (p : M x) : ∀ i, M (update σ j x i) := by
  intro i
  by_cases t : i = j
  · rw [t,update_self]; exact p
  rw [update_of_ne t]; exact a _

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem handle (m : Skolem.Seed M) (h : Low φ) (j : ℕ) (r : Replies M (counter e j φ))
    (p : M x) (a : ∀ i, M (σ i)) (b : ∀ i, M (τ i))
    (g : L y) (w : IsReal y) (v : ¬eval L (e x) σ (update τ j y) φ) :
    ∃ z, M z ∧ IsReal z ∧ ¬eval L (e x) σ (update τ j z) φ := by
  let trim (f : Assign A) (i : ℕ) := if i < φ.width then f i else tag₀ A
  have inc {u : Assign A} (d : ∀ i, M (u i)) (i : ℕ) : M (trim u i) := by
    unfold trim
    split
    · exact d _
    exact m.numbers _
  have l {u t : Assign A} (eq : pack u φ.width = pack (trim t) φ.width)
      {k i} (t₀ : φ.free k i) : u i = t i :=
    (pack_inj eq i (F.below_width t₀)).trans (if_pos (F.below_width t₀))
  have f {u t : Assign A} (h₁ : pack u φ.width = pack (trim σ) φ.width)
      (h₂ : pack t φ.width = pack (trim τ) φ.width) (z : Obj A) :
      eval L (e x) u (update t j z) φ ↔ eval L (e x) σ (update τ j z) φ := by
    refine vars h (fun _ r => l h₁ r) ?_
    intro i t
    by_cases q : i = j
    · simp [q]
    rw [update_of_ne q,update_of_ne q,l h₂ t]
  obtain ⟨z,n,u,i,_,k,_,eq,o,t⟩ := r _
    (m.pair p (m.pair (m.pack (inc a) φ.width) (m.pack (inc b) φ.width)))
    ⟨y,g,x,trim σ,fun _ j => if_neg (Nat.not_lt.mpr j),
      trim τ,fun _ j => if_neg (Nat.not_lt.mpr j),rfl,w,mt (f rfl rfl _).mp v⟩
  obtain ⟨rfl,q⟩ := pair_split eq
  obtain ⟨u₁,u₂⟩ := pair_split q
  exact ⟨z,n,o,mt (f u₁ u₂ _).mpr t⟩

def Correct (e : VariablePred A) (φ : Form) (M : Obj A → Prop) :=
  ∀ x, M x → ∀ σ τ : Assign A, (∀ i, M (σ i)) → (∀ i, M (τ i)) →
    (eval L (e x) σ τ φ ↔ eval M (e x) σ τ φ)

theorem reflect_low (d : Varies e) (h : Low φ) : Often (Correct e φ) := by
  induction h with
  | bot | equ | tst | bit | occ => exact Often.base s fun _ _ _ _ _ _ _ _ _ => Iff.rfl
  | imp _ _ f g =>
    exact (f.and s g).imp fun _ _ _ u x p σ τ a b =>
      imp_congr (u.1 x p σ τ a b) (u.2 x p σ τ a b)
  | num i _ f =>
    refine f.imp ?_
    intro M m _ l x p σ τ a b
    simp only [eval]
    refine forall_congr' fun z => imp_congr_right fun u => l x p _ _ (update_in a _ ?_) b
    obtain ⟨j,rfl⟩ := (numbers _ _).mp u
    exact m.numbers _
  | real j h f =>
    refine (f.and s (Often.request (counter_def s d j h))).imp ?_
    intro M m _ l x p σ τ a b
    simp only [eval]
    constructor
    · exact fun z y u w => (l.1 x p _ _ a (update_in b _ u)).mp (z y (m.sub u) w)
    intro k y g w
    by_contra v
    obtain ⟨z,n,o,t⟩ := handle m h j l.2 p a b g w v
    exact t ((l.1 x p _ _ a (update_in b _ n)).mpr (k z n o))

#print axioms reflect_low
end Inner

end OneY.WeakTR.Source
