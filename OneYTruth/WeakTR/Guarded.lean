import OneYTruth.WeakTR.Approximate

/-! A guarded fixed point on relations on physical worlds. Guardedness is proved against actual strict descent, with no logical positivity requirement. -/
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

abbrev Relator (T : Type) := World → T → Prop

def Guarded {T : Type} (F : Relator T → Relator T) :=
  ∀ w X Y, (∀ v, v.rank < w.rank → X v = Y v) → F X w = F Y w

namespace Guarded
variable {T : Type} {F : Relator T → Relator T}

theorem exists_fix (d : Guarded F) : ∃ X, F X = X := by
  classical
  let R : World → World → Prop := fun v w => v.rank < w.rank
  have wf : WellFounded R := InvImage.wf World.rank wellFounded_lt
  let bot := fun _ : T => False
  let B : (w : World) → ((v : World) → R v w → T → Prop) → T → Prop :=
    fun w g => F (fun v => if t : R v w then g v t else bot) w
  let X : Relator T := wf.fix B
  refine ⟨X,funext fun w => ?_⟩
  have a : X w = B w (fun v _ => X v) := WellFounded.fix_eq wf B w
  conv => rhs; rw [a]
  apply d
  intro v l
  rw [dif_pos (show R v w from l)]

def fix (d : Guarded F) := d.exists_fix.choose
theorem fix_eq (d : Guarded F) (w) : F d.fix w = d.fix w :=
  congrFun d.exists_fix.choose_spec w

theorem unique (d : Guarded F) (X : Relator T) (h : F X = X) : d.fix = X := by
  funext w
  induction w using (InvImage.wf World.rank wellFounded_lt).induction with
  | h w ih => exact (d.fix_eq w).symm.trans ((d w _ _ ih).trans (congrFun h w))

end Guarded

theorem Has.frozen {X : RealName} (e : X.ok a) (p : (X.get i).Has w)
    (d : Fixes w.word v.word w.stop) (h : v.rank ≤ w.rank) (t : w.known ⊆ v.known)
    (b : a ≤ w.stop) (l : a ≤ v.stop) : (X.get i).Has v := by
  have z := (e i).2 strictMono_id b (show ((X.get i).map id).Here w w.stop by
    rw [Value.ident]; exact p) (v:=v) strictMono_id l t (fun _ u =>
      Image.fixed h t d (u.trans_le b))
  change ((X.get i).map id).Has v at z
  rwa [Value.ident] at z


#print axioms Guarded.exists_fix
#print axioms Has.frozen

end

end Value

end Run

end OneY.WeakTR
