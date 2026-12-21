import OneYTruth.WeakTR.Ordered

/-! Public gate opening from the literal formula of the theory. -/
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

variable {e : Entry}

theorem openFromOrder (h : Safe w a σ) (b : wellOrder.shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D (n+48) w) (d : Owns P w σ true wellOrder)
    (q : Usable w.word e w.stop) (pre : e.T < a)
    (e₀ : (Diagram.read σ).ok e.z)
    (body : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ r, Child P k ((Diagram.read σ).map f) j v r (f e.T) v.stop → Win P v) :
    Win P w := by
  have m : ht w.word e.T < (Charge a D).cost w.word := by
    rw [Charge,offset_cost]
    exact (full_lt (heads q.reach h.2.2.1 pre)).trans_le (Nat.le_add_right _ _)
  have s := ind_bound (read_ok h.1) P
  apply takeArg (A:=indAll P (Diagram.read σ)) c
    ⟨s.recv P,by exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩,h.low l⟩ _ s
  · intro v t r y
    have a₁ : Shift w a D v id := .inr ⟨rfl,t⟩
    exact test_admissible (h.advance a₁) b l (Reserve.less r (by omega)) (d.move h b a₁) (by
      rw [Store.ident]; exact y)
  intro v f p r j₀
  have t : Shift w a D v f := .inl p
  have q₀ : Usable v.word (e.map f) v.stop := by
    obtain ⟨_,_,z,x⟩ := p
    rw [← x.endAt]
    exact x.map.entry (z.entry q m) (Nat.lt_succ_self _)
  have m₀ : ht v.word (e.map f).T < (Charge (f a) D).cost v.word := by
    rw [Charge,offset_cost]
    exact (full_lt (heads q₀.reach (h.advance t).2.2.1 (t.mono pre))).trans_le
      (Nat.le_add_right _ _)
  rw [ind_map] at j₀
  apply initialRequest (k:=k) (j:=j) q₀ (e₀.shift t.mono) j₀
    ((pay_map r).lower (by omega) : Fuel (f a) D (n+2) v) m₀
  intro o g s r₀ y z
  apply body o _ ((Travel.one t).comp (.one (.inl s))) (pay_map (a:=f a) (f:=g) r₀) y
  rw [← Diagram.compose]; exact z

#print axioms openFromOrder

end

end Value

end Run

end OneY.WeakTR
