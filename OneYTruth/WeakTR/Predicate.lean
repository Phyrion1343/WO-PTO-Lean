import OneYTruth.WeakTR.ParametersOf

/-! Class names supply a uniform family of values indexed by a number and an actual real. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

namespace Value
variable {A B C : Value}

open OmegaY.PTO.Gap.Aux Source ACA

/-- The body is parameterized by a relocation on the declaration
as well as by the name supplied by a caller. -/
structure ClassName where
  fee : Price
  body : (ℕ → ℕ) → ℕ → RealName → Value
  grade : ∀ f i X, (body f i X).fee = fee.map f
  subst : ∀ f g i X, (body f i X).map g = body (g ∘ f) i (X.map g)

namespace ClassName

def map (f : ℕ → ℕ) (Z : ClassName) : ClassName where
  fee := Z.fee.map f
  body g := Z.body (g ∘ f)
  grade _ i X := (Z.grade _ i X).trans (Price.compose _ _ _).symm
  subst _ h i X := Z.subst _ h i X

@[simp] theorem ident (Z : ClassName) : Z.map id = Z := by simp [map]
theorem compose (Z : ClassName) (f g) : (Z.map f).map g = Z.map (g ∘ f) := by
  simp only [map,Price.compose]; rfl

def ok (a : ℕ) (Z : ClassName) := ∀ f g, Prior a f g → Z.map f = Z.map g

theorem ok.move {Z : ClassName} (h : Z.ok x) (m : StrictMono f) : (Z.map f).ok (f x) := by
  intro g g' e
  rw [compose,compose]
  exact h _ _ fun _ l => e _ (m l)

def empty (P : Presentation) : ClassName where
  fee := .lit 2
  body _ _ _ := Value.bot P
  grade _ _ _ := rfl
  subst _ _ _ _ := by rw [Value.bot,program_map]; rfl

end ClassName

abbrev Store := Val ℕ RealName ClassName

namespace Store
variable {σ τ : Store}

def lift (f : ℕ → ℕ) (σ : Store) : Store :=
  ⟨σ.num,RealName.map f ∘ σ.real,ClassName.map f ∘ σ.ord⟩

@[simp] theorem ident (σ : Store) : lift id σ = σ := by
  simp [lift,show RealName.map id = id from funext RealName.ident,
    show ClassName.map id = id from funext ClassName.ident]

theorem compose (σ : Store) (f g) : lift g (lift f σ) = lift (g ∘ f) σ := by
  unfold lift
  exact congrArg₂ (Val.mk σ.num) (funext fun _ => RealName.compose _ _ _)
    (funext fun _ => ClassName.compose _ _ _)

def ready (a : ℕ) (σ : Store) :=
  (∀ i, (σ.real i).ok a) ∧ ∀ i, (σ.ord i).ok a

theorem ready.agree (h : ready a σ) (e : Prior a f g) : lift f σ = lift g σ :=
  congrArg₂ (Val.mk σ.num) (funext fun i => RealName.sort.support (h.1 i) e)
    (funext fun i => h.2 i _ _ e)

theorem ready.move (h : ready a σ) (e : StrictMono f) : ready (f a) (lift f σ) :=
  ⟨fun i => RealName.sort.shift (h.1 i) e,fun i => (h.2 i).move e⟩

theorem ready.later (h : ready a σ) (e : a ≤ b) : ready b σ :=
  ⟨fun i => RealName.sort.later (h.1 i) e,fun i _ _ r => h.2 i _ _ (r.short e)⟩

theorem ready.sub (h : ready a σ) (ρ : Names) : ready a (σ.subst ρ) :=
  ⟨fun i => h.1 (ρ.real i),fun i => h.2 (ρ.ord i)⟩

end Store
#print axioms Store.ready.agree

end Value

end Run

end OneY.WeakTR
