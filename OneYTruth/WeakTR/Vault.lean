import OneYTruth.WeakTR.Progress

/-! Each receipt stores the old progress premise at a genuine earlier address. -/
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

def archive (P : Presentation) (R : Vault) (E : Diagram) (a i : ℕ) : Test :=
  fun f v => Reserve v (.lit 7) 2 v.stop ∧
    (priorAll P (E.map f) (coin R (E.map f) (f a)) i).Has v

theorem rebase_archive (P : Presentation) (R : Vault) (E : Diagram) (a i : ℕ) (f) :
    (archive P R E a i).rebase f = archive P R (E.map f) (f a) i := by
  funext g v
  simp only [Test.rebase,archive,Diagram.compose,comp_apply]

def stepVault (P : Presentation) (k : ℕ) (R : Vault) : Vault :=
  fun w ⟨E,b,i⟩ => ∃ a x y z, E.ok a ∧ 13 < ht w.word a ∧
    Receipt w k b a x y z (archive P R E a i)

theorem vault_guard (P : Presentation) (k : ℕ) : Guarded (stepVault P k) := by
  intro w R U same
  funext ⟨E,b,i⟩
  apply propext
  have aeq (a z : ℕ) :
      Filed w z (archive P R E a i) ↔ Filed w z (archive P U E a i) := by
    refine forall_congr' fun v => forall_congr' fun f => forall_congr' fun l => ?_
    exact and_congr Iff.rfl
      (prior_same (coin_like (w:=v) (fun _ d => same _ (d.trans_lt l.step)) _ _) P _ i).here
  constructor
  · rintro ⟨a,x,y,z,m,l,h⟩
    exact ⟨a,x,y,z,m,l,h.ready,(aeq a z).mp h.record⟩
  rintro ⟨a,x,y,z,m,l,h⟩
  exact ⟨a,x,y,z,m,l,h.ready,(aeq a z).mpr h.record⟩

def ledger (P : Presentation) (k : ℕ) := (vault_guard P k).fix

def token (P : Presentation) (k : ℕ) (E : Diagram) (a : ℕ) :=
  coin (ledger P k) E a

theorem token_map (P : Presentation) (k : ℕ) (E : Diagram) (a : ℕ) (f) :
    (token P k E a).map f = token P k (E.map f) (f a) :=
  coin_map _ _ _ _

theorem token_ok (P : Presentation) (k : ℕ) (h : E.ok a) (l : a < b) :
    (token P k E a).ok b := coin_ok _ h l

theorem token_iff :
    ((token P k E b).get i).Has w ↔ b < w.stop ∧
      ∃ a x y z, E.ok a ∧ 13 < ht w.word a ∧
        Receipt w k b a x y z (archive P (ledger P k) E a i) := by
  change b < w.stop ∧ Stable (ledger P k) w (E.map id) b i ↔ _
  rw [Diagram.ident]
  constructor
  · rintro ⟨l,h⟩
    have h₀ := h w id (Image.fixed le_rfl Set.Subset.rfl
      (show Fixes w.word w.word w.stop from ⟨fun _ _ => rfl, fun _ _ => rfl⟩) l)
    rw [Diagram.ident,ledger,← (vault_guard P k).fix_eq w] at h₀
    exact ⟨l,h₀⟩
  rintro ⟨l,a,x,y,z,m,j,d⟩
  refine ⟨l,?_⟩
  intro v f r
  have e := d.move r
  rw [rebase_archive] at e
  rw [ledger,← (vault_guard P k).fix_eq v]
  exact ⟨f a,f x,f y,f z,m.shift r.map.mono,
    j.trans_le (r.map.taller (Nat.lt_succ_of_le d.ready.1.reach.lt.le)),e⟩

#print axioms vault_guard
#print axioms token_iff

end

end Value

end Run

end OneY.WeakTR
