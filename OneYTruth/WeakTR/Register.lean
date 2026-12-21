import OneYTruth.WeakTR.Layout

/-! A finite typed register. The output interface of a recursion and each instantiated history are separate names. -/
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

def retains (P : Presentation) (w : World) (σ : Store) (ρ : Env) (φ : Source.Form) :=
  Owns P w (σ.subst (Env.read ρ)) true φ

def Prev (n : ℕ) (σ τ : Store) :=
  ∀ i, i < n → σ.num i = τ.num i ∧ σ.real i = τ.real i ∧ σ.ord i = τ.ord i

theorem Prev.fixed (u : Prev n σ τ) (d : Older ρ n) :
    σ.subst (Env.read ρ) = τ.subst (Env.read ρ) := by
  exact congrArg₂ (fun a b => Val.mk a b (σ.ord ∘ (Env.read ρ).ord))
    (show σ.num ∘ (Env.read ρ).num = τ.num ∘ (Env.read ρ).num from
      funext fun i => (u _ (d .num i)).1)
    (show σ.real ∘ (Env.read ρ).real = τ.real ∘ (Env.read ρ).real from
      funext fun i => (u _ (d .set i)).2.1)
    |>.trans (congrArg (Val.mk _ _) (show σ.ord ∘ (Env.read ρ).ord = τ.ord ∘ (Env.read ρ).ord from
      funext fun i => (u _ (d .ord i)).2.2))

theorem Prev.initial (u : Prev n σ τ) (l : 0 < n) (h : Initial w σ) : Initial w τ := by
  obtain ⟨j,r,_⟩ := u _ l
  exact ⟨r.symm.trans h.1,j ▸ h.2⟩

theorem Prev.retains (u : Prev n σ τ) (l : Older ρ n) (h : retains P w σ ρ φ) :
    retains P w τ ρ φ := by unfold Value.retains; rw [← u.fixed l]; exact h

theorem Prev.num (σ : Store) (n i : ℕ) : Prev n σ (putN σ n i) :=
  fun _ r => ⟨(update_of_ne r.ne _ _).symm,rfl,rfl⟩

theorem Prev.real (σ : Store) (n : ℕ) (X : RealName) : Prev n σ (putR σ n X) :=
  fun _ r => ⟨rfl,(update_of_ne r.ne _ _).symm,rfl⟩

def putC (σ : Store) (i : ℕ) (Z : ClassName) : Store := {σ with ord := update σ.ord i Z}

theorem Prev.ord (σ : Store) (n : ℕ) (Z : ClassName) : Prev n σ (putC σ n Z) :=
  fun _ r => ⟨rfl,rfl,(update_of_ne r.ne _ _).symm⟩

theorem pickN (u : retains P w σ (seatPick ρ .num i φ) (pickForm .num i φ)) :
    Owns P w (putN (σ.subst (Env.read ρ)) i (σ.num (name (.pick ρ .num i φ)))) true
      (pickForm .num i φ) := by
  rw [← sub_num]; exact u

theorem choose_N (u : Owns P w (putN (σ.subst (Env.read ρ)) i j) true (pickForm .num i φ)) :
    retains P w (putN σ (name (.pick ρ .num i φ)) j) (seatPick ρ .num i φ) (pickForm .num i φ) := by
  unfold retains seatPick
  rw [sub_num,← (Prev.num _ _ _).fixed (pick_old _ _ _ _)]
  simpa only [putN,update_self] using u

theorem choose_R {X : RealName}
    (u : Owns P w (putR (σ.subst (Env.read ρ)) i X) true (pickForm .set i φ)) :
    retains P w (putR σ (name (.pick ρ .set i φ)) X) (seatPick ρ .set i φ) (pickForm .set i φ) := by
  unfold retains seatPick
  rw [sub_real,← (Prev.real _ _ _).fixed (pick_old _ _ _ _)]
  simpa only [putR,update_self] using u

theorem oldPick (ρ S i φ) : Older (seatPick ρ S i φ) (name (.pick ρ S i φ)+1) :=
  ((pick_old _ _ _ _).mono (Nat.le_succ _)).put _ _ (Nat.lt_succ_self _)

theorem oldSeat (ρ φ i) : Older (seat ρ φ i) (name (.sectionAt ρ φ i)+1) :=
  ((((key_old ρ φ).mono ((prior ρ φ i).1.le.trans (Nat.le_succ _))).put _ _
    (Nat.lt_succ_of_le (prior ρ φ i).2.le)).put _ _
    (Nat.lt_succ_of_le (prior ρ φ i).1.le)).put _ _ (Nat.lt_succ_self _)

#print axioms Prev.fixed
#print axioms choose_R

end

end Value

end Run

end OneY.WeakTR
