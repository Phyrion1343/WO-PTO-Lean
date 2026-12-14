import OneYTruth.Gap.GOneCalcPlan
import OneYTruth.ACA.GeoPlanReading
import OneYTruth.OmegaPTO.FormulaLower

/-! A parameterized interpretation of the ordinary finite plan language.
Variable zero is the internal last layer. Variable one is scratch space
for pairing. Source variables, including binders, start at slot two. -/
namespace OmegaY.PTO.Gap.GOneCalc
open OneY.PairPTO OneY.PairPTO.ACA PairClause Transfer PlanLanguage Geo Raw Function
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

inductive Mode
  | direct (i : ℕ)
  | indexed (i : ℕ)
  | layers

def Mode.interp (A : Raw W) (r : N) : Mode → N → N → Prop
  | .direct i => W i
  | .indexed i => fun x y => W i (A.pair r x) y
  | .layers => fun x _ => ¬ W lessIndex r x

def Mode.expr (x y : ℕ) : Mode → Fml
  | .direct i => .rel i (x+2) (y+2)
  | .indexed i => .ex 1 (.and (.and (.rel fstIndex 1 0) (.rel sndIndex 1 (x+2))) (.rel i 1 (y+2)))
  | .layers => .neg (.rel lessIndex 0 (x+2))

theorem Mode.expr_real (A : Raw W) (d : Mode) (x y : ℕ) (ρ : ℕ → N) :
    (d.expr x y).Real W P ρ ↔ d.interp A (ρ 0) (ρ (x+2)) (ρ (y+2)) := by
  cases d with
  | direct | layers => rfl
  | indexed i =>
    simp (disch := omega) only [expr,interp,Fml.Real,update_self,update_of_ne,A.fst_graph,A.snd_graph]
    constructor
    · rintro ⟨z,⟨e,f⟩,h⟩
      rwa [e,f,A.pair_unpair]
    exact fun h => ⟨_,⟨(A.left_pair _ _).symm,(A.right_pair _ _).symm⟩,h⟩

def expand (d : ℕ → Mode) : Fml → Fml
  | .eq x y => .eq (x+2) (y+2)
  | .rel i x y => (d i).expr x y
  | .pred x => .pred (x+2)
  | .neg p => .neg (expand d p)
  | .and p q => .and (expand d p) (expand d q)
  | .ex i p => .ex (i+2) (expand d p)

theorem expand_pure (d : ℕ → Mode) (p : Fml) (hp : p.Pure) : (expand d p).Pure := by
  induction p with
  | eq => trivial
  | rel i x y => rw [expand]; cases d i <;> simp [Mode.expr,Fml.Pure]
  | pred => contradiction
  | neg _ ih | ex _ _ ih => exact ih hp
  | and _ _ ih jh => exact ⟨ih hp.1,jh hp.2⟩

def slice (d : ℕ → Mode) (A : Raw W) (r : N) : ℕ → N → N → Prop :=
  fun i => (d i).interp A r

theorem expand_real (d : ℕ → Mode) (A : Raw W) (p : Fml) (ρ : ℕ → N) :
    (expand d p).Real W P ρ ↔ p.Real (slice d A (ρ 0)) P (fun i => ρ (i+2)) := by
  induction p generalizing ρ with
  | eq | pred => rfl
  | rel i x y => exact Mode.expr_real A (d i) x y ρ
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex i p ih =>
    refine exists_congr fun v => ?_
    rw [ih,update_of_ne (show 0 ≠ i+2 by omega)]
    have e : (fun j => update ρ (i+2) v (j+2)) = update (fun j => ρ (j+2)) i v := by
      funext j
      by_cases h : j = i
      · subst j; simp
      rw [update_of_ne (by omega : j+2 ≠ i+2),update_of_ne h]
    rw [e]

theorem slice_truth (h : Transfer standard W P) (d : ℕ → Mode) (A : Raw W)
    (p : Fml) (hp : p.Pure)
    (t : ∀ r ρ, p.Real (slice d standardModel r) (fun _ => False) ρ) (r : N) :
    p.Real (slice d A r) P (fun _ => r) := by
  exact (expand_real d A p (fun _ => r)).mp
    (h.truth _ (expand_pure d p hp) (fun σ => (expand_real d standardModel p σ).mpr (t _ _)) _)

#print axioms slice_truth
end OmegaY.PTO.Gap.GOneCalc
