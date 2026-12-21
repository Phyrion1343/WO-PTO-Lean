import OneYTruth.WeakTR.PublicCall

/-! A strict history cell carries the domain bit, the relation bit and a callable class entry. -/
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

def guardedPair (E : Diagram) (j i : ℕ) (A : Value) : Value where
  fee := (Price.lit 2).join A.fee
  give f w b := (E.link j i).give f w b ∧ A.give f w b
  move d h := ⟨(E.link j i).move d.1 h,A.move d.2 h⟩
  across := by
    intro f w v b k d h l
    rw [Price.map,Price.cost,max_lt_iff] at l
    exact ⟨(E.link j i).across d.1 h l.1,A.across d.2 h l.2⟩

theorem pair_map (E : Diagram) (j i : ℕ) (A : Value) (f) :
    (guardedPair E j i A).map f = guardedPair (E.map f) j i (A.map f) := rfl

theorem pair_has : (guardedPair E j i A).Has w ↔ (E.link j i).Has w ∧ A.Has w := Iff.rfl

theorem Same.guard (h : Same w A B) (E : Diagram) (j i : ℕ) :
    Same w (guardedPair E j i A) (guardedPair E j i B) :=
  ⟨congrArg (Price.join (.lit 2)) h.1,fun f _ t => and_congr Iff.rfl (h.2 f _ t)⟩

def restrictTo (E : Diagram) (Z : ClassName) (i : ℕ) : ClassName where
  fee := (Price.lit 2).join Z.fee
  body f j X := guardedPair (E.map f) j i (Z.body f j X)
  grade f j X := congrArg (Price.join (.lit 2)) (Z.grade f j X)
  subst f g j X := by rw [pair_map,Diagram.compose,Z.subst]

theorem restrict_map (E : Diagram) (Z : ClassName) (i : ℕ) (f) :
    (restrictTo E Z i).map f = restrictTo (E.map f) (Z.map f) i := by
  simp only [ClassName.map,restrictTo,Diagram.compose,Price.map]

theorem restrict_ok (d : E.ok b) (h : Z.ok b) (i) : (restrictTo E Z i).ok b := by
  intro f g e
  rw [restrict_map,restrict_map,d.fixed e,h f g e]

def Agree (w : World) (Z W : ClassName) := ∀ f i X, Same w (Z.body f i X) (W.body f i X)

theorem Agree.restrict (h : Agree w Z W) (E : Diagram) (i) :
    Agree w (restrictTo E Z i) (restrictTo E W i) :=
  fun f j X => (h f j X).guard (E.map f) j i

theorem Agree.move (h : Agree w Z W) (f) : Agree w (Z.map f) (W.map f) :=
  fun g i => h (g ∘ f) i

structure Match (w : World) (σ τ : Store) : Prop where
  num : σ.num = τ.num
  real : σ.real = τ.real
  ord : ∀ i, Agree w (σ.ord i) (τ.ord i)

theorem Match.move (h : Match w σ τ) (f) : Match w (lift f σ) (lift f τ) :=
  ⟨h.num,congrArg (fun r => RealName.map f ∘ r) h.real,fun i => (h.ord i).move f⟩

theorem Match.val (h : Match w σ τ) (P : Presentation) (φ : Source.Form) :
    Same w (denote P σ φ) (denote P τ φ) := by
  induction φ generalizing σ τ with
  | atom a =>
    cases a with
    | call i f r =>
      simp only [denote,label,atom,h.num,h.real]
      exact h.ord _ _ _ _
    | _ =>
      simp only [denote,label,atom,Meaning.const,h.num,h.real]
      exact Same.refl _ _
  | imp φ ψ ih jh => exact (ih h).arr (jh h) P
  | all s i φ ih =>
    cases s with
    | num =>
      apply Same.all (F:=(label P φ).famN σ i) (G:=(label P φ).famN τ i) (ih h).1 _ P
      intro f x
      have t := h.move f
      exact ih (σ:=putN (lift f σ) i x) (τ:=putN (lift f τ) i x)
        ⟨by simp only [putN,t.num],t.real,t.ord⟩
    | set =>
      apply Same.all (F:=(label P φ).famR σ i) (G:=(label P φ).famR τ i) (ih h).1 _ P
      intro f X
      have t := h.move f
      exact ih (σ:=putR (lift f σ) i X) (τ:=putR (lift f τ) i X)
        ⟨t.num,by simp only [putR,t.real],t.ord⟩
    | ord => exact Same.refl _ _

#print axioms Match.val

end

end Value

end Run

end OneY.WeakTR
