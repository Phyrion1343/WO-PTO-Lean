import OneYTruth.WeakTR.BothSorts

/-! All polarities of any flat body, by induction on the actual numerical 1-Y rank and then on syntax. -/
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

theorem fragment (P : Presentation) (k : ℕ) (φ : Source.Form) (l : Low ψ) :
    Fragment P k φ ψ := by
  induction l with
  | bot | equ | tst | bit =>
    intro _ _ _ _ _ _ _ _ _ d r
    exact Has.send r d
  | occ Z j x =>
    intro _ σ i w a b τ h c d r
    change ((restrictTo (Diagram.read σ) (keyClass P k φ σ a) i).body id (τ.num j)
      (τ.real x)).Has w at d
    change (recv P ((restrictTo (Diagram.read σ) (keyClass P k φ σ b) i).body id (τ.num j)
      (τ.real x))).Has w at r
    rw [restricted_value] at d r
    exact guardedCall h.pair h.earlier (c.less (show 3 ≤ 4 by decide)) h.wide (h.names.1 x) d r
  | imp _ _ ih jh => exact ih.imp jh
  | num i _ ih => exact ih.num i
  | real i _ ih => exact ih.real i

theorem convertAt (P : Presentation) (g : widthOf φ ≤ k) (l : Low φ) (w : World) :
    Convert P k φ w := by
  induction w using (InvImage.wf World.rank wellFounded_lt).induction with
  | h w ih =>
    intro σ i a b X cp r
    have e : Earlier P k φ w := ih
    exact fragment P k φ (Low.both (Low.bit 0 1) l) le_rfl
      (σ:=σ) (τ:=params σ i X) (i:=i) (a:=a) (b:=b)
      ⟨cp,e,params_ready cp.ready r i,g⟩

#print axioms convertAt

end

end Value

end Run

end OneY.WeakTR
