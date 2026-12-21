import OneYTruth.WeakTR.Iff

/-! A free-variable calculation on the realized values themselves, including their action after arbitrary copies. -/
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

open Source.Book
variable {ρ : Env} {Γ H : Sheet} {S : Kind}

theorem putN_putR (σ : Store) (i j r : ℕ) (X : RealName) :
    putN (putR σ j X) i r = putR (putN σ i r) j X := rfl

theorem fresh_set (P : Presentation) (l : Low φ) (z : ¬φ.free .set j) (σ : Store)
    (X : RealName) : denote P (putR σ j X) φ = denote P σ φ := by
  induction l generalizing σ X with
  | bot | equ | tst => rfl
  | bit x Y =>
    have e : Y ≠ j := fun h => z (.inr ⟨rfl,h.symm⟩)
    change (update σ.real j X Y).get (σ.num x) = _
    rw [update_of_ne e]; rfl
  | occ Z x Y =>
    have e : Y ≠ j := fun h => z (.inr (.inr (.inl ⟨rfl,0,h.symm⟩)))
    change (σ.ord Z).body id (σ.num x) (update σ.real j X Y) = _
    rw [update_of_ne e]; rfl
  | @imp p q _ _ ih jh =>
    change arr P (denote P (putR σ j X) p) (denote P (putR σ j X) q) = _
    rw [ih (fun e => z (.inl e)),jh (fun e => z (.inr e))]; rfl
  | @num p i _ ih =>
    apply congrArg (universal P)
    apply familyEq
    · exact (label P p).grade _ _ rfl
    intro f x
    simp only [famN,liftR]
    exact ih (fun e => z ⟨by simp,e⟩) (putN (lift f σ) i x) _
  | @real p i _ ih =>
    by_cases e : j = i
    · subst i; exact put_real P _ _ _ _
    apply congrArg (universal P)
    apply familyEq
    · exact (label P p).grade _ _ rfl
    intro f x
    simp only [famR,liftR]
    have d : putR (putR (lift f σ) j (X.map f)) i x =
        putR (putR (lift f σ) i x) j (X.map f) := by
      simp only [putR,update_comm e]
    rw [d]
    exact ih (fun r => z ⟨fun _ => e,r⟩) _ _

theorem same_num (P : Presentation) (l : Low φ)
    (h : ∀ i, φ.free .num i → σ.num i = τ.num i)
    (r : σ.real = τ.real) (o : σ.ord = τ.ord) :
    denote P σ φ = denote P τ φ := by
  induction l generalizing σ τ with
  | bot => rfl
  | equ i j =>
    change truth P (σ.num i = σ.num j) = truth P (τ.num i = τ.num j)
    rw [h i ⟨rfl,.inl rfl⟩,h j ⟨rfl,.inr rfl⟩]
  | tst t i j =>
    change truth P (ACA.standard t (σ.num i) (σ.num j)) =
      truth P (ACA.standard t (τ.num i) (τ.num j))
    rw [h i ⟨rfl,.inl rfl⟩,h j ⟨rfl,.inr rfl⟩]
  | bit i X =>
    change (σ.real X).get (σ.num i) = (τ.real X).get (τ.num i)
    rw [h i (.inl ⟨rfl,rfl⟩),r]
  | occ Z i X =>
    change (σ.ord Z).body id (σ.num i) (σ.real X) = (τ.ord Z).body id (τ.num i) (τ.real X)
    rw [h i (.inr (.inl ⟨rfl,0,rfl⟩)),r,o]
  | @imp p q _ _ ih jh =>
    exact congrArg₂ (arr P) (ih (fun i a => h i (.inl a)) r o) (jh (fun i a => h i (.inr a)) r o)
  | @num p i _ ih =>
    apply congrArg (universal P)
    apply familyEq
    · exact (label P p).grade _ _ o
    intro f x
    apply ih
    · intro j a
      change update σ.num i x j = update τ.num i x j
      by_cases b : j = i
      · simp [b]
      simp only [update_of_ne b,h j ⟨fun _ => b,a⟩]
    · simp [famN,lift,putN,r]
    simp [famN,lift,putN,o]
  | @real p i _ ih =>
    apply congrArg (universal P)
    apply familyEq
    · exact (label P p).grade _ _ o
    intro f x
    apply ih
    · exact fun j a => h j ⟨by simp,a⟩
    · simp [famR,lift,putR,r]
    simp [famR,lift,putR,o]

#print axioms fresh_set

end

end Value

end Run

end OneY.WeakTR
