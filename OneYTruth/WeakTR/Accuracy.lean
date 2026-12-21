import OneYTruth.WeakTR.Supply

/-! Truth of the pure numerical part at the worlds which still fail the query. -/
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

def Accurate (P : Presentation) (φ : Source.Form) (T : (ℕ → ℕ) → Prop) :=
  ∃ n : ℕ, ∀ {D}, φ.shape.depth ≤ D → ∀ {w a σ δ}, Safe w a σ → Fuel a D n w →
    ¬ Win P w → Owns P w σ δ φ → Claim.Signed δ (T σ.num)

variable {T U : (ℕ → ℕ) → Prop}

theorem Accurate.supplies (u : Accurate P φ T) (h : ∀ x, T x) : Supplies P φ := by
  obtain ⟨n,r⟩ := u
  refine ⟨n,φ.shape.depth,?_⟩
  intro D b w a σ k c e
  by_contra l
  exact Claim.neg.mp (r b k c l e) (h _)

theorem Accurate.imp (u : Accurate P φ T) (z : Accurate P ψ U) :
    Accurate P (.imp φ ψ) (fun x => T x → U x) := by
  obtain ⟨i,r⟩ := u
  obtain ⟨j,s⟩ := z
  refine ⟨max i j+2,?_⟩
  intro D b w a σ δ h c l e
  have t : max φ.shape.depth ψ.shape.depth + 1 ≤ D := b
  have x : φ.shape.depth ≤ D := by omega
  have y : ψ.shape.depth ≤ D := by omega
  cases δ with
  | true =>
    apply Claim.pos.mpr
    intro hu
    by_contra hv
    apply l
    apply Value.split h c x
    · intro v f m p t
      apply Value.split (h.advance m) p y
      · intro v' g o q k
        by_contra l'
        exact hv (Claim.pos.mp (s y (σ:=lift g (lift f σ)) ((h.advance m).advance o) (q.lower (le_max_right _ _)) l' k))
      intro v' g o _ k
      exact Owns.arrow ((e.move h b m).move (h.advance m) b o) (t.move (h.advance m) x o) k
    intro v f m p t
    by_contra l'
    exact Claim.neg.mp (r x (σ:=lift f σ) (h.advance m) (p.lower (by omega)) l' t) hu
  | false =>
    apply Claim.neg.mpr
    intro htu
    apply l
    apply e.deny h c b
    intro v f m p t k
    by_contra l'
    exact Claim.neg.mp (s y (h.advance m) (p.lower (by omega)) l' k)
      (htu (Claim.pos.mp (r x (σ:=lift f σ) (h.advance m) (p.lower (by omega)) l' t)))

theorem Accurate.all (u : Accurate P φ T) (i : ℕ) :
    Accurate P (.all .num i φ) (fun x => ∀ k, T (update x i k)) := by
  obtain ⟨n,r⟩ := u
  refine ⟨n+1,?_⟩
  intro D b w a σ δ h c l e
  have x : φ.shape.depth ≤ D := Nat.le_of_succ_le b
  cases δ with
  | true =>
    apply Claim.pos.mpr
    intro k
    by_contra hy
    apply l
    apply e.atNum h c b k
    intro v f m p t
    by_contra l'
    exact hy (Claim.pos.mp (r x ((h.advance m).num _ _) p l' t))
  | false =>
    apply Claim.neg.mpr
    intro ht
    apply l
    apply e.denyNum h c b
    intro v f m p k t
    by_contra l'
    exact Claim.neg.mp (r x ((h.advance m).num _ _) p l' t) (ht k)

theorem accurateBot (P : Presentation) : Accurate P F.bot (fun _ => False) :=
  ⟨0,by intro D b w a σ δ _ _ l e; exact Owns.truth l e⟩

theorem accurateNum (P : Presentation) (i j : ℕ) : Accurate P (equ i j) (fun x => x i = x j) :=
  ⟨0,by intro D b w a σ δ _ _ l e; exact Owns.truth l e⟩

theorem accurateTest (P : Presentation) (t i j : ℕ) :
    Accurate P (tst t i j) (fun x => ACA.standard t (x i) (x j)) :=
  ⟨0,by intro D b w a σ δ _ _ l e; exact Owns.truth l e⟩

theorem Accurate.neg (u : Accurate P φ T) : Accurate P φ.neg (fun x => ¬ T x) :=
  u.imp (accurateBot P)

theorem Accurate.both (u : Accurate P φ T) (z : Accurate P ψ U) :
    Accurate P (φ.both ψ) (fun x => T x ∧ U x) := by
  simpa only [_root_.not_imp,not_not,F.both] using (u.imp z.neg).neg

theorem Accurate.ex (u : Accurate P φ T) (i : ℕ) :
    Accurate P (F.ex .num i φ) (fun x => ∃ k, T (update x i k)) := by
  simpa only [not_forall,not_not,F.ex] using (u.neg.all i).neg

#print axioms Accurate.imp
#print axioms Accurate.all

end

end Value

end Run

end OneY.WeakTR
