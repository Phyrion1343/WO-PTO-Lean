import OneYTruth.WeakTR.Excursion

/-! Eliminating and introducing existential witnesses in the ordinary two-sorted calculus. -/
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

theorem ex_depth (e : (F.ex .num i φ).shape.depth ≤ D) : φ.shape.depth ≤ D :=
  neg_depth (depth_body (neg_depth e))

theorem Owns.witness (d : Owns P w σ true (F.ex .num i φ)) (h : Safe w a σ)
    (c : Fuel a D (n+3) w) (l : (F.ex .num i φ).shape.depth ≤ D)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ y, Owns P v (putN (lift f σ) i y) true φ → Win P v) : Win P w := by
  apply Owns.flipY (φ:=F.all .num i φ.neg) d h c l
  intro v f t u r
  apply r.denyNum (h.advance t) u (neg_depth l)
  intro o g z m y k
  apply Owns.flipN (φ:=φ) k (((h.advance t).advance z).num i y) m (depth_body (neg_depth l))
  intro v₁ g₁ y₁ q₁ j
  apply rest v₁ _ ((Travel.one t).comp ((Travel.one z).comp (.one y₁))) q₁ y
  rw [← Store.compose,← Store.compose]; exact j

theorem Owns.exclude (d : Owns P w σ false (F.ex .num i φ)) (h : Safe w a σ)
    (c : Fuel a D (n+4) w) (l : (F.ex .num i φ).shape.depth ≤ D) (y : ℕ)
    (rest : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      Owns P v (putN (lift f σ) i y) false φ → Win P v) : Win P w := by
  apply Owns.flipN (φ:=F.all .num i φ.neg) d h c l
  intro v f t u r
  apply r.atNum (h.advance t) u (neg_depth l) y
  intro o g z m k
  apply Owns.flipY (φ:=φ) k (((h.advance t).advance z).num i y) m (depth_body (neg_depth l))
  intro v₁ g₁ y₁ q₁ j
  apply rest v₁ _ ((Travel.one t).comp ((Travel.one z).comp (.one y₁))) (q₁.lower (Nat.le_succ _))
  rw [← Store.compose,← Store.compose]; exact j

theorem Owns.fst_read (d : Owns P w σ true (tst ACA.Raw.fstIndex i j)) (u : ¬ Win P w) :
    (σ.num i).unpair.1 = σ.num j :=
  ((ACA.Raw.standardModel.fst_graph _ _).mp (Claim.pos.mp (Owns.truth u d))).symm

theorem Owns.snd_read (d : Owns P w σ true (tst ACA.Raw.sndIndex i j)) (u : ¬ Win P w) :
    (σ.num i).unpair.2 = σ.num j :=
  ((ACA.Raw.standardModel.snd_graph _ _).mp (Claim.pos.mp (Owns.truth u d))).symm

theorem Owns.fst_fail (d : Owns P w σ false (tst ACA.Raw.fstIndex i j))
    (r : (σ.num i).unpair.1 = σ.num j) : Win P w := by
  by_contra u
  exact Claim.neg.mp (Owns.truth u d) ((ACA.Raw.standardModel.fst_graph _ _).mpr r.symm)

theorem Owns.snd_fail (d : Owns P w σ false (tst ACA.Raw.sndIndex i j))
    (r : (σ.num i).unpair.2 = σ.num j) : Win P w := by
  by_contra u
  exact Claim.neg.mp (Owns.truth u d) ((ACA.Raw.standardModel.snd_graph _ _).mpr r.symm)

#print axioms Owns.witness
#print axioms Owns.fst_read

end

end Value

end Run

end OneY.WeakTR
