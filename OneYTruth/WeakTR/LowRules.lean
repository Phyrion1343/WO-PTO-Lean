import OneYTruth.WeakTR.SafePass

/-! Allocation and invocation in the bounded language of formulas with no class quantifiers. -/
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

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

theorem pay_map (h : Reserve v ((Charge a D).map f) n v.stop) : Fuel (f a) D n v := by
  simpa only [Fuel,Charge,offset_map] using h

theorem split (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : φ.shape.depth ≤ D)
    (yes : ∀ v f, Shift w a D v f → Fuel (f a) D n v → Owns P v (lift f σ) true φ → Win P v)
    (no : ∀ v f, Shift w a D v f → Fuel (f a) D n v → Owns P v (lift f σ) false φ → Win P v) :
    Win P w := by
  apply takeArg (A:=denote P σ φ) p (h.fits P false b) _ ((label P φ).closed h.1)
  · intro v e r g
    apply no v id (.inr ⟨rfl,e⟩) r
    rw [Store.ident]; exact g
  intro v f e r g
  rw [denote_move] at g
  exact yes v f (.inl e) (pay_map r) g

theorem Owns.contra (d : Owns P w σ false φ) (e : Owns P w σ true φ) : Win P w :=
  Has.send d e

theorem Owns.arrow (d : Owns P w σ true (.imp φ ψ))
    (e : Owns P w σ true φ) (m : Owns P w σ false ψ) : Win P w :=
  Has.apply d e m

theorem Owns.deny (d : Owns P w σ false (.imp φ ψ))
    (h : Safe w a σ) (p : Fuel a D (n+1) w) (b : (F.imp φ ψ).shape.depth ≤ D)
    (body : ∀ v f, Shift w a D v f → Fuel (f a) D n v → Owns P v (lift f σ) true φ →
      Owns P v (lift f σ) false ψ → Win P v) : Win P w := by
  apply makeFun (A:=denote P σ φ) (B:=denote P σ ψ) p (h.fits P true b)
    ((label P φ).closed h.1) ((label P ψ).closed h.1)
  · intro v f e r i j
    rw [denote_move] at i j
    exact body v f (.inl e) (pay_map r) i j
  intro v m _ e
  have t := d.move h b (.inr ⟨rfl,m⟩ : Shift w a D v id)
  rw [Store.ident] at t
  exact t.contra e

theorem Owns.num (d : Owns P w σ true (.all .num i φ)) (x : ℕ)
    (e : Owns P w (putN σ i x) false φ) : Win P w := by
  apply Has.inst (F:=famN (label P φ) σ i) d (x:=x) trivial
  simp only [famN,Store.ident]; exact e

theorem Owns.real (d : Owns P w σ true (.all .set i φ)) {X : RealName} (l : X.ok w.stop)
    (e : Owns P w (putR σ i X) false φ) : Win P w := by
  apply Has.inst (F:=famR (label P φ) σ i) d (x:=X) l
  simp only [famR,Store.ident]; exact e

theorem bound_num (M : Meaning) (h : ready a σ) (i : ℕ) : (M.famN σ i).Bound a := by
  refine ⟨fun f g d => congrArg fee (M.closed h _ _ d),?_⟩
  intro f g d
  simp only [famN,h.agree d]

theorem bound_real (M : Meaning) (h : ready a σ) (i : ℕ) : (M.famR σ i).Bound a := by
  refine ⟨fun f g d => congrArg fee (M.closed h _ _ d),?_⟩
  intro f g d
  simp only [famR,h.agree d]

#print axioms split
#print axioms Owns.deny

end

end Value

end Run

end OneY.WeakTR
