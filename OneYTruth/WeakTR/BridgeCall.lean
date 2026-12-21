import OneYTruth.WeakTR.Renew

/-! Translating the recursive argument. The two child tickets are compared only after the receiver runs. -/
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

theorem wide (h : widthOf φ ≤ k) : 2 < k := by unfold widthOf at h;omega

theorem activeCall (cp : CompareAt P k σ i w a b) (e : Earlier P k φ w)
    (z : Reserve w (ceiling2 a b k) 2 w.stop) (g : widthOf φ ≤ k) (t : X.ok w.stop)
    (edge₀ : ((Diagram.read σ).link j i).Has w)
    (d : (leafValue P k φ σ a j X).Has w)
    (v₀ : Child P k (Diagram.read σ) j w y b w.stop)
    (r : (recv P (piece P k φ σ y j X)).Has w) : Win P w := by
  rcases cp.source with h|h
  · have p := ceil_left w.word a b (show 1 < k by have := wide g;omega)
    have u := ceil_right w.word a b (show 0 < k by have := wide g;omega)
    apply h.request edge₀ z (by omega)
    intro v f s q x m
    have t₀ := d.pass s p
    rw [leaf_map] at t₀
    have r₀ := r.pass s (((v₀.active.tier.piece_cost P k φ σ j X g).2.trans_le
      v₀.height).trans u)
    rw [recv_move,piece_map] at r₀
    exact rotate (cp.pass s (by omega) u) (e.move s.earlier) (ceiling_pass q) g (s.real t)
      t₀ m (v₀.pass s cp.right.reach.lt ((full_lt v₀.reach).trans u)) r₀
  exact sendLeaf d cp.left (v₀.extend h) r g

abbrev guardedPiece (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (a i j : ℕ) (X : RealName) :=
  guardedPair (Diagram.read σ) j i (leafValue P k φ σ a j X)

theorem guardedCall (cp : CompareAt P k σ i w a b) (e : Earlier P k φ w)
    (z : Reserve w (ceiling2 a b k) 3 w.stop) (g : widthOf φ ≤ k) (t : X.ok w.stop)
    (d : (guardedPiece P k φ σ a i j X).Has w)
    (r : (recv P (guardedPiece P k φ σ b i j X)).Has w) : Win P w := by
  obtain ⟨l,h⟩ := pair_has.mp d
  have g₀ := wide g
  have p := ceil_left w.word a b (show 1 < k by omega)
  have u := ceil_right w.word a b g₀
  have t₀ := cp.left.high
  have t₁ := cp.right.high
  have small : 2 < (ceiling2 a b k).cost w.word := by omega
  apply storeLeaf (i:=j) (k:=k) (φ:=φ) cp.ready t cp.right z (by omega)
  · intro v f s q y m k₁
    have m₁ := h.pass s p
    rw [leaf_map] at m₁
    exact activeCall (cp.pass s (by omega) (by omega)) (e.move s.earlier)
      (ceiling_pass q) g (s.real t) (l.pass s small) m₁ m k₁
  intro v s _ m
  apply Has.send (r.cross s ?_) (pair_has.mpr ⟨l.cross s small,m⟩)
  change max 2 (ht w.word b + 1) + 1 < (ceiling2 a b k).cost w.word
  omega

theorem restricted_value (P : Presentation) (k : ℕ) (φ : Source.Form)
    (σ : Store) (a i j : ℕ) (X : RealName) :
    (restrictTo (Diagram.read σ) (keyClass P k φ σ a) i).body id j X =
      guardedPiece P k φ σ a i j X := by
  simp only [restrictTo,Diagram.ident]; rfl

#print axioms guardedCall

end

end Value

end Run

end OneY.WeakTR
