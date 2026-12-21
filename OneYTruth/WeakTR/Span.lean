import OneYTruth.WeakTR.Separator

/-! Uniform separation of the interfaces of one request from its allocated column. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y n i j r N k l : ℕ} {f g : ℕ → ℕ}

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

theorem Shift.downward (u : Shift w a D v f) (l : full w.word x a) : Shift w x D v f := by
  have h : (Charge x D).cost w.word ≤ (Charge a D).cost w.word := by
    simp only [Charge,offset_cost]; exact Nat.add_le_add_right (full_lt l).le _
  rcases u with ⟨t,i,r,g⟩|⟨rfl,t⟩
  · exact .inl ⟨t,i,r.lower h,g⟩
  exact .inr ⟨rfl,t.lower h⟩

structure Span (w : World) (a b x D : ℕ) (σ : Store) : Prop where
  gate : Stopper w a b
  under : full w.word x b
  space : ht w.word x + 2*D < ht w.word b
  names : ready b σ
  safe : Safe w x σ

theorem Under.higher (d : Under s x p) (t : full s x y) : Under s y p :=
  ⟨d.anchors.extend t d.low,d.low.trans (full_lt t).le⟩

theorem Safe.higher (h : Safe w x σ) (l : full w.word x a) (r : full w.word a w.stop) :
    Safe w a σ :=
  ⟨h.1,h.2.1.trans (full_lt l).le,r,fun i => (h.2.2.2 i).higher l⟩

namespace Span
variable (z : Span w a b x D σ)
include z

theorem high : full w.word x a := extend z.under z.gate.earlier

theorem active : Safe w a σ := z.safe.higher z.high z.gate.available

theorem move (l : Shift w a D v f) : Span v (f a) (f b) (f x) D (lift f σ) := by
  have e := (l.image z.gate.access.lt).map
  exact ⟨z.gate.move l,e.allRows z.under (Nat.lt_succ_self _),
    by
      have h := e.room (i:=2*D+1) z.under (by rw [← Nat.add_assoc]; exact z.space) (Nat.lt_succ_self _)
      rw [← Nat.add_assoc] at h; exact h,
    z.names.move l.mono,z.safe.advance (l.downward z.high)⟩

theorem travel (l : Travel w a D v f) : Span v (f a) (f b) (f x) D (lift f σ) := by
  induction l generalizing x b σ with
  | one l => exact z.move l
  | comp _ _ i j => rw [← Store.compose]; exact j (i z)

theorem receive (c : Fuel a D (n+1) w) (e : Owns P w τ true φ)
    (r : τ.ord = σ.ord) (l : φ.shape.depth ≤ D)
    (rest : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      w.stop ≤ f b → lift f σ = σ → Owns P v τ true φ → Win P v) : Win P w := by
  have u : (denote P τ φ).fee = (denote P σ φ).fee := (label P φ).grade _ _ r
  obtain ⟨i,k⟩ := z.safe.level P φ
  have j := z.space
  apply z.gate.receive c e
  · rw [Signed,u]; omega
  · rw [Signed,u]
    exact Price.modify (s:=w.word) i (fun _ a _ => extend a z.safe.2.2.1)
  intro v f m q p t
  have a₀ := z.names.agree p
  rw [Store.ident] at a₀
  exact rest v f m q t a₀

end Span

#print axioms Span.receive

end

end Value

end Run

end OneY.WeakTR
