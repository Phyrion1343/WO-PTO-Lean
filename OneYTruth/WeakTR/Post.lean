import OneYTruth.WeakTR.Mail

/-! An actual second copy of the active block leaves a frozen value at its new declaration head. -/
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

variable {m : ℕ}

theorem atSplit (e : Split w.word v.word m k y f) (t : top w.word m = 1)
    (n : w.known ⊆ v.known) : Landing w k v (f m) :=
  ⟨History.descent_lt e.descent,n,e.old,e.root.ge,
    ⟨m,t,e.pay,fun j h => e.cross _ _ (down e.pay h.le) h⟩,fun d h => e.cross _ _ d h⟩

theorem Lock.post (z : Lock w a D k m) (c : Fuel a D 1 w)
    (b : A.Bound m) (p : A.fee.At w.word w.stop)
    (l : A.fee.cost w.word < (Charge a k).cost w.word)
    (u : A.Has w) (e : (recv P (mail m A)).Has w) : Win P w := by
  obtain ⟨v,y,t,r⟩ := Reserve.space c Set.Subset.rfl
  apply Win.back _ t.step r
  have price := charge_inc w a z.low
  have small : 3 < (Charge a D).cost w.word := by
    have := z.low; rw [Charge,offset_cost]; omega
  have d := t.second.owe z.paid price
  have m₀ := t.first.below z.earlier
  have y₀ : y < v.stop := (t.path 0 (by omega)).lt
  have tip := (t.second.same.topValue z.earlier).symm.trans z.tip
  obtain ⟨o,f,s⟩ := split_at d.2 (.inl tip) m₀.le y₀
  let w' : World := ⟨o,v.known⟩
  have h : Future v y w' f := by
    have x := History.descent_lt s.descent
    exact ⟨⟨x.le,Set.Subset.rfl,s.new⟩,x,s.terminal.symm⟩
  have r' := e.pass (p:=Charge a D) ⟨v,y,t.first,h⟩ small
  rw [recv_move,mail_map,b f id s.fixed,Value.ident] at r'
  apply Win.back (v:=w') _ s.descent rfl
  apply Has.send r'
  apply (mail_has _ _).mpr
  refine ⟨(s.new.mono m₀).trans_eq h.endAt,?_⟩
  have v' : A.Has v := u.cross t.second (l.trans price)
  apply v'.cross (atSplit (v:=w') s tip Set.Subset.rfl)
  rw [← p.agree t.second.same le_rfl,← z.paid.1.agree t.second.same z.earlier.le]
  exact l

theorem vacant (h : Safe w a σ) (c : Fuel a D (n+1) w) (l : k < D)
    (body : ∀ v m, Lock v a D k m → Safe v a σ → ready m σ →
      Shift w a D v id → Fuel a D n v → Win P v) : Win P w := by
  obtain ⟨v,m,t,r⟩ := Reserve.space c Set.Subset.rfl
  apply Win.back _ t.step r
  have u : Shift w a D v id := .inr ⟨rfl,t.second⟩
  have z := h.advance u
  rw [Store.ident] at z
  refine body v m ⟨l,t.one,?_,?_⟩ z (h.1.later t.first.later) u t.right
  · exact t.first.price ((offset_at _ _ _ _).mpr h.2.2.1) (charge_inc _ _ l)
  have p : (Charge a k).At w.word w.stop := (offset_at _ _ _ _).mpr h.2.2.1
  rw [← p.agree t.first.same le_rfl]
  exact t.path _ (charge_inc _ _ l)

#print axioms Lock.post
#print axioms vacant

end

end Value

end Run

end OneY.WeakTR
