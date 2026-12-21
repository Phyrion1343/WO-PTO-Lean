import OneYTruth.WeakTR.Protected

/-! A one-variable class parameter suffices for any flat body. Ignore all earlier class names. -/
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

open OmegaY.PTO.Gap.Aux Source

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

variable {L M X Y : RealName} {m : ℕ}

variable {E : Diagram} {R U : Vault}

open Source.Book

variable {Z W : ClassName}

def cover (σ : Store) (Z : ClassName) : Store := ⟨σ.num,σ.real,fun _ => Z⟩

theorem cover_map (σ : Store) (Z : ClassName) (f) :
    lift f (cover σ Z) = cover (lift f σ) (Z.map f) := rfl

theorem Body.covered (l : Body φ) (P : Presentation) (σ : Store) :
    denote P σ φ = denote P (cover σ (σ.ord 0)) φ := by
  obtain ⟨l,r⟩ := l
  induction l generalizing σ with
  | bot | equ | tst | bit => rfl
  | occ z i X =>
    have g := r z (.inl ⟨rfl,0,rfl⟩)
    subst z; rfl
  | @imp φ ψ _ _ ih jh =>
    exact congrArg₂ (arr P) (ih σ (fun i h => r i (.inl h)))
      (jh σ (fun i h => r i (.inr h)))
  | @num p i _ ih =>
    have s := fun τ => ih τ (fun j h => r j ⟨by simp,h⟩)
    apply congrArg (universal P)
    apply familyEq
    · exact congrArg Value.fee (s σ)
    intro f x
    exact s (putN (lift f σ) i x)
  | @real p i _ ih =>
    have s := fun τ => ih τ (fun j h => r j ⟨by simp,h⟩)
    apply congrArg (universal P)
    apply familyEq
    · exact congrArg Value.fee (s σ)
    intro f x
    exact s (putR (lift f σ) i x)

def params (σ : Store) (i : ℕ) (X : RealName) := putR (putN σ 0 i) 0 X

abbrev inside (φ : Source.Form) := (bit 0 1).both φ

def payload (P : Presentation) (φ : Source.Form) (σ : Store) (Z : ClassName) (i : ℕ)
    (X : RealName) := denote P
      (cover (params σ i X) (restrictTo (Diagram.read σ) Z i)) (inside φ)

theorem stage_value (h : Body φ) (P : Presentation) (σ : Store) (Z : ClassName) (i)
    (X : RealName) :
    denote P (putR (stage σ i Z (restrictTo (Diagram.read σ) Z i)) 0 X) (inside φ) =
      payload P φ σ Z i X := by
  have b : Body (inside φ) := by
    refine ⟨Low.both (.bit ..) h.1,?_⟩
    intro j t
    rcases t with ((t|t|t)|t)
    · simp [bit,F.free,Atom.used] at t
    · exact h.2 j t
    · exact False.elim t
    exact False.elim t
  rw [Body.covered b]
  simp only [stage,putR,putC,update_self]; rfl

theorem payload_map (P : Presentation) (φ : Source.Form) (σ : Store) (Z : ClassName)
    (i : ℕ) (X : RealName) (f) : (payload P φ σ Z i X).map f =
      payload P φ (lift f σ) (Z.map f) i (X.map f) := by
  simp only [payload,denote_move,cover_map,params,liftR,liftN,restrict_map,read_lift]

theorem Agree.payload_eq (h : Agree w Z W) (P : Presentation) (φ : Source.Form)
    (σ : Store) (i) (X : RealName) : Same w (payload P φ σ Z i X) (payload P φ σ W i X) :=
  Match.val (σ:=cover (params σ i X) (restrictTo (Diagram.read σ) Z i))
    (τ:=cover (params σ i X) (restrictTo (Diagram.read σ) W i))
    ⟨rfl,rfl,fun _ => h.restrict _ _⟩ P _

#print axioms Body.covered
#print axioms stage_value

end

end Value

end Run

end OneY.WeakTR
