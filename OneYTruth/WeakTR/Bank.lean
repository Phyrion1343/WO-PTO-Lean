import OneYTruth.WeakTR.Payload

/-! The recursive predicate in a fixed band. Its only entry asks for a qualified strictly lower ticket and a receiver. -/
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

abbrev Record := Store × ℕ × ℕ × RealName
abbrev Bank := Relator Record
variable {J K : Bank}

def demand (J : Bank) (σ : Store) (a i : ℕ) (X : RealName) : Test :=
  fun f v => J v (lift f σ,f a,i,X.map f)

def callable (J : Bank) (σ : Store) (a : ℕ) : ClassName where
  fee := (Price.rent a).up
  body f i X := program (Price.rent (f a)).up (demand J (lift f σ) (f a) i X)
  grade _ _ _ := rfl
  subst f g i X := by
    rw [program_map]
    refine congrArg (program _) ?_
    funext z w
    simp only [Test.rebase,demand,Store.compose,RealName.compose,comp_apply]
    rfl

theorem callable_map (J : Bank) (σ : Store) (a : ℕ) (f) :
    (callable J σ a).map f = callable J (lift f σ) (f a) := by
  simp only [ClassName.map,callable,Store.compose,comp_apply,Price.map]

theorem callable_agree (d : ∀ v : World, v.rank < w.rank → J v = K v) (σ : Store) (a : ℕ) :
    Agree w (callable J σ a) (callable K σ a) := by
  intro f i X
  apply Same.program rfl
  intro v l g
  simp only [demand,d v l]

def advanceBank (P : Presentation) (k : ℕ) (φ : Source.Form) (J : Bank) : Bank :=
  fun w ⟨σ,a,i,X⟩ => ∀ b, Child P k (Diagram.read σ) i w b a w.stop →
    (recv P (payload P φ σ (callable J σ b) i X)).Has w → Win P w

theorem guardBank (P : Presentation) (k : ℕ) (φ : Source.Form) : Guarded (advanceBank P k φ) := by
  intro w J K l
  funext ⟨σ,a,i,X⟩
  apply propext
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  exact imp_congr ((((callable_agree l σ b).payload_eq P φ σ i X).recv P).here) Iff.rfl

def bank (P : Presentation) (k : ℕ) (φ : Source.Form) := (guardBank P k φ).fix
def keyClass (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store) (a : ℕ) :=
  callable (bank P k φ) σ a

def leafValue (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store) (a i : ℕ) (X : RealName) :=
  (keyClass P k φ σ a).body id i X

def piece (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store) (a i : ℕ) (X : RealName) :=
  payload P φ σ (keyClass P k φ σ a) i X

theorem key_map (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store) (a : ℕ) (f) :
    (keyClass P k φ σ a).map f = keyClass P k φ (lift f σ) (f a) := callable_map _ _ _ _

theorem key_ok (h : ready b σ) (l : a < b) (P : Presentation) (k : ℕ) (φ : Source.Form) :
    (keyClass P k φ σ a).ok b := by
  intro f g r
  rw [key_map,key_map,h.agree r,r _ l]

theorem leaf_map (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (a i : ℕ) (X : RealName) (f) :
    (leafValue P k φ σ a i X).map f = leafValue P k φ (lift f σ) (f a) i (X.map f) := by
  unfold leafValue
  rw [ClassName.subst,← key_map]; rfl

theorem piece_map (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (a i : ℕ) (X : RealName) (f) :
    (piece P k φ σ a i X).map f = piece P k φ (lift f σ) (f a) i (X.map f) := by
  rw [piece,payload_map,key_map]; rfl

theorem leaf_program (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (a i : ℕ) (X : RealName) : leafValue P k φ σ a i X =
      program (Price.rent a).up (demand (bank P k φ) σ a i X) := by
  simp only [leafValue,keyClass,callable,Store.ident,id_eq]

theorem bank_iff :
    bank P k φ w (σ,a,i,X) ↔ ∀ b, Child P k (Diagram.read σ) i w b a w.stop →
      (recv P (piece P k φ σ b i X)).Has w → Win P w := by
  conv => lhs; rw [bank,← (guardBank P k φ).fix_eq w]
  exact Iff.rfl

#print axioms guardBank
#print axioms bank_iff

end

end Value

end Run

end OneY.WeakTR
