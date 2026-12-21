import OneYTruth.WeakTR.Witness

/-! The numerical edge formula computes exactly the paired bit used in private requests. -/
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

abbrev arc := edge 2 1 0

theorem Owns.unpack (d : Owns P w σ true arc) (h : Safe w a σ)
    (u : Fuel a D (n+9) w) (e : arc.shape.depth ≤ D)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      (((σ.real 2).map f).get (Nat.pair (σ.num 1) (σ.num 0))).Has v → Win P v) : Win P w := by
  apply Owns.witness d h u e
  intro v f p m x y
  have h₁ := (h.travel p).num 3 x
  apply Owns.bothY y h₁ m (ex_depth e)
  intro v₁ g t q y₁ y₂
  by_cases z : Win P v₁
  · exact z
  have z₁ : x.unpair.1 = σ.num 1 := by
    simpa [lift,putN] using y₁.fst_read z
  apply Owns.bothY y₂ (h₁.travel t) q (both_depth (ex_depth e)).2
  intro o j r s a₀ b₀
  by_cases e₀ : Win P o
  · exact e₀
  have z₂ : x.unpair.2 = σ.num 0 := by
    simpa [lift,putN] using a₀.snd_read e₀
  apply rest o _ ((p.comp t).comp r) s
  rw [← z₁,← z₂,Nat.pair_unpair,← RealName.compose,← RealName.compose]
  change ((((σ.real 2).map f).map g).map j |>.get (update σ.num 3 x 3)).Has o at b₀
  rwa [update_self] at b₀

theorem Owns.pack (d : Owns P w σ false arc) (h : Safe w a σ)
    (m : Fuel a D 14 w) (e : arc.shape.depth ≤ D) (l : 6 ≤ D)
    (u : ((σ.real 2).get (Nat.pair (σ.num 1) (σ.num 0))).Has w) : Win P w := by
  let x := Nat.pair (σ.num 1) (σ.num 0)
  apply Owns.exclude d h m e x
  intro v f t q y
  have h₁ := (h.travel t).num 3 x
  apply Owns.bothN y h₁ q (ex_depth e)
  · intro v₁ g _ _ d₁
    apply d₁.fst_fail
    simp [lift,putN,x]
  intro v₁ g p n y₁
  apply Owns.bothN y₁ (h₁.travel p) n (both_depth (ex_depth e)).2
  · intro v₂ j _ _ d₁
    apply d₁.snd_fail
    simp [lift,putN,x]
  intro o j r _ b
  have z := Has.get_travel u ((t.comp p).comp r) h.2.2.1.lt ((h.low l).low (by decide))
  rw [← RealName.compose,← RealName.compose] at z
  change (recv P (((((σ.real 2).map f).map g).map j).get (update σ.num 3 x 3))).Has o at b
  rw [update_self] at b
  exact b.send z

#print axioms Owns.unpack
#print axioms Owns.pack

end

end Value

end Run

end OneY.WeakTR
