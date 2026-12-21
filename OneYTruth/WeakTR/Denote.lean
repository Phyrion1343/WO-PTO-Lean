import OneYTruth.WeakTR.Predicate

/-! Interpreting the low formula language. Neither numbers nor real arguments can alter a type's fee. -/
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

open Store
open scoped Classical
noncomputable section

structure Meaning where
  val : Store → Value
  natural : ∀ σ f, (val σ).map f = val (lift f σ)
  grade : ∀ σ τ, σ.ord = τ.ord → (val σ).fee = (val τ).fee

namespace Meaning
variable {σ τ : Store} {M : Meaning}
variable (P)

def truth (P : Presentation) (a : Prop) := if a then unit else bot P

theorem truth_move (a : Prop) (f) : (truth P a).map f = truth P a := by
  unfold truth
  split
  · rfl
  rw [bot,program_map]; rfl

theorem truth_fee (a : Prop) : (truth P a).fee = .lit 2 := by
  unfold truth; split <;> rfl

def const (R : (ℕ → ℕ) → Prop) : Meaning where
  val σ := truth P (R σ.num)
  natural _ _ := truth_move _ _ _
  grade _ _ _ := (truth_fee _ _).trans (truth_fee _ _).symm

def atom : Atom 0 1 1 → Meaning
  | .numEq i j => const P fun t => t i = t j
  | .test i x y => const P fun t => standard i (t x) (t y)
  | .mem i X => ⟨fun σ => (σ.real X).get (σ.num i),fun _ _ => rfl,
      fun σ τ _ => ((σ.real X).small _).trans ((τ.real X).small _).symm⟩
  | .call _ u a => ⟨fun σ => (σ.ord (u 0)).body id (σ.num (a.num 0)) (σ.real (a.real 0)),
      fun σ f => (σ.ord _).subst id f _ _,by
        intro σ τ e
        simp only [ClassName.grade,e]⟩
  | .legal _ | .same .. => const P fun _ => True
  | _ => const P fun _ => False

def arrow (M N : Meaning) : Meaning where
  val σ := arr P (M.val σ) (N.val σ)
  natural σ f := by rw [arr_move,M.natural,N.natural]
  grade σ τ h := by rw [arr_fee,arr_fee,M.grade _ _ h,N.grade _ _ h]

def putN (σ : Store) (i x : ℕ) : Store := {σ with num := update σ.num i x}
def putR (σ : Store) (i : ℕ) (x : RealName) : Store := {σ with real := update σ.real i x}

theorem liftN (σ : Store) (f i x) : lift f (putN σ i x) = putN (lift f σ) i x := rfl
theorem liftR (σ : Store) (f i x) : lift f (putR σ i x) = putR (lift f σ) i (x.map f) := by
  simp only [putR,lift,comp_update]

def famN (M : Meaning) (σ : Store) (i : ℕ) : Family numbers where
  fee := (M.val σ).fee
  body f x := M.val (putN (lift f σ) i x)
  grade f x := by
    rw [M.grade (putN (lift f σ) i x) (lift f σ) rfl,← M.natural]; rfl
  subst f g x := by rw [M.natural,liftN,Store.compose]; rfl

def famR (M : Meaning) (σ : Store) (i : ℕ) : Family RealName.sort where
  fee := (M.val σ).fee
  body f x := M.val (putR (lift f σ) i x)
  grade f x := by
    rw [M.grade (putR (lift f σ) i x) (lift f σ) rfl,← M.natural]; rfl
  subst f g x := by rw [M.natural,liftR,Store.compose]; rfl

theorem familyEq {X : Type} {D : SortData X} {F G : Family D}
    (h : F.fee = G.fee) (m : ∀ f x, F.body f x = G.body f x) : F = G := by
  have : F.body = G.body := funext fun f => funext (m f)
  cases F; cases G; simp_all

def num (i : ℕ) (M : Meaning) : Meaning where
  val σ := universal P (M.famN σ i)
  natural σ f := by
    rw [universal_map]
    apply congrArg (universal P)
    apply familyEq
    · change (M.val σ).fee.map f = (M.val (lift f σ)).fee; rw [← M.natural]; rfl
    intro g x; simp only [Family.map,famN,Store.compose]
  grade σ τ h := congrArg (fun p : Price => p.up.up) (M.grade _ _ h)

def real (i : ℕ) (M : Meaning) : Meaning where
  val σ := universal P (M.famR σ i)
  natural σ f := by
    rw [universal_map]
    apply congrArg (universal P)
    apply familyEq
    · change (M.val σ).fee.map f = (M.val (lift f σ)).fee; rw [← M.natural]; rfl
    intro g x; simp only [Family.map,famR,Store.compose]
  grade σ τ h := congrArg (fun p : Price => p.up.up) (M.grade _ _ h)

def label : Source.Form → Meaning
  | .atom a => atom P a
  | .imp a b => arrow P (label a) (label b)
  | .all .num x a => num P x (label a)
  | .all .set X a => real P X (label a)
  | .all .ord _ _ => const P fun _ => False

theorem closed (M : Meaning) (e : ready a σ) : (M.val σ).Bound a := by
  intro f g l; rw [M.natural,M.natural,e.agree l]

#print axioms label
#print axioms closed
end Meaning
end

end Value

end Run

end OneY.WeakTR
