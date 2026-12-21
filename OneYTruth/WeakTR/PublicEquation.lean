import OneYTruth.WeakTR.PublicBand

/-! Opening a published predicate, then converting a qualified bounded result back to the public body. -/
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

namespace Public
variable (pub : Public w a D σ φ b)
include pub

theorem unfoldAt (p : Fuel a D 1 w) (t : X.ok w.stop)
    (r : (leafValue P (widthOf φ) φ σ b i X).Has w)
    (z : (recv P (piece P (widthOf φ) φ σ b i X)).Has w)
    (u : Child P (widthOf φ) (Diagram.read σ) i w x b w.stop) : Win P w := by
  have l := pub.limit
  have d : 2 < widthOf φ := wide le_rfl
  have t₀ := u.active.tier
  have p₀ := t₀.piece_cost P (widthOf φ) φ σ i X le_rfl
  have t₁ := u.height
  have u₀ := piece_bound pub.base.1 t t₀.reach.lt P (widthOf φ) φ i
  apply takeArg p ⟨u₀.recv P,p₀.1,(p₀.2.trans_le t₁).trans (by omega)⟩ _ u₀
  · intro v m _ r₀
    have g : ht w.word b+1 < (Charge a D).cost w.word := by omega
    exact sendLeaf (r.cross m g) (pub.tier.cross m (by omega))
      (u.cross m pub.tier.reach.lt (by omega)) r₀ le_rfl
  intro v f m c r₀
  have p₁ := pub.move (.one (.inl m))
  have u₁ := u.pass m pub.tier.reach.lt (by omega)
  have cp : CompareAt P (widthOf φ) (lift f σ) i v (f x) (f b) :=
    ⟨u₁.active.tier,p₁.tier,p₁.base.1,.inl u₁.active,.inr u₁.reach⟩
  have z₀ := z.pass m ((pub.tier.piece_cost P (widthOf φ) φ σ i X le_rfl).2.trans l)
  rw [recv_move,piece_map] at z₀
  rw [piece_map] at r₀
  exact convertAt P le_rfl pub.valid.1 v cp (m.real t)
    (p₁.funding (pay_map c) cp (full_lt u₁.reach).le le_rfl) r₀ z₀

theorem forward (p : Fuel a D 49 w) (t : X.ok w.stop)
    (r : (leafValue P (widthOf φ) φ σ b i X).Has w)
    (z : (recv P (piece P (widthOf φ) φ σ b i X)).Has w)
    (s : Owns P w σ true wellOrder) (l : 6 ≤ D) (h : wellOrder.shape.depth ≤ D) :
    Win P w := by
  have pass (v f) (m : Travel w a D v f) :
      (leafValue P (widthOf φ) φ (lift f σ) (f b) i (X.map f)).Has v ∧
      (recv P (piece P (widthOf φ) φ (lift f σ) (f b) i (X.map f))).Has v := by
    clear s p l h
    induction m generalizing b σ X with
    | one j =>
      have t₀ := pub.limit
      have d : 2 < widthOf φ := wide le_rfl
      have r₀ := j.has r (show ht _ b + 1 < _ from by omega)
      have z₀ := j.has z ((pub.tier.piece_cost P (widthOf φ) φ σ i X le_rfl).2.trans t₀)
      rw [leaf_map] at r₀
      rw [recv_move,piece_map] at z₀
      exact ⟨r₀,z₀⟩
    | @comp w v o a D f g m n ih jh =>
      have d := ih pub t r z
      rw [← Store.compose,← RealName.compose]
      exact jh (pub.move m) (t.travel m) d.1 d.2
  apply pub.openGate s l h p i
  intro v f m c y u
  exact (pub.move m).unfoldAt c (t.travel m) (pass v f m).1 (pass v f m).2 u

end Public
#print axioms Public.forward

end

end Value

end Run

end OneY.WeakTR
