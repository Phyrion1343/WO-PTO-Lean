import OneYTruth.WeakTR.Edges

/-! A failed progressive real supplies an actual prior_failure in the domain and another failed bit. -/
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

theorem below_prior (u : E.ok w.stop) (x : X.ok w.stop)
    (h : Safe w a σ) (l : 6 ≤ D) (c : Fuel a D (n+2) w)
    (q : (recv P (priorAll P E X i)).Has w)
    (body : ∀ v f, Travel w a D v f → Fuel (f a) D n v → ∀ j,
      ((E.map f).link j i).Has v → (recv P ((X.map f).get j)).Has v → Win P v) :
    Win P w := by
  have d : (implications P E X i).Bound w.stop := by
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro f g m
    simp only [implications,u.fixed m,
      show X.map f = X.map g from RealName.sort.support x m]
  apply bind_all (F:=implications P E X i) c d ⟨trivial,trivial⟩ ((h.low l).low (by decide : 6 ≤ 13))
  · intro v f p r j _ y
    have t₁ : Shift w a D v f := .inl p
    have b := (u.step t₁).link_bound j i
    have e := (x.step t₁ j).1
    have g := (h.advance t₁).low l
    apply makeFun (pay_map r) ⟨b.arr e P,by rw [arr_fee,(X.map f).small]; exact ⟨trivial,trivial⟩,
      by rw [arr_fee,(X.map f).small]; exact g.low (by decide : 4 ≤ 13)⟩ b e
    · intro o j₀ s t z m
      apply body o _ ((Travel.one t₁).comp (.one (.inl s))) (pay_map (a:=f a) (f:=j₀) t) j
      · rw [← Diagram.compose]; exact z
      rw [← RealName.compose]; exact m
    intro o j₀ _ z
    have small : (recv P ((implications P E X i).body f j)).fee.cost v.word = 5 := by
      simp only [implications,recv_fee,arr_fee,RealName.small]; rfl
    exact Has.send (y.cross j₀ (small.trans_lt (g.low (by decide : 5 ≤ 13)))) z
  intro v e _ t
  exact Has.send (q.cross e ((h.low l).low (by decide : 7 ≤ 13))) t

theorem prior_failure (u : E.ok w.stop) (x : X.ok w.stop)
    (h : Safe w a σ) (l : 6 ≤ D) (c : Fuel a D (n+4) w)
    (d : (progressive P E X).Has w) (m : (recv P (X.get i)).Has w)
    (body : ∀ v f, Travel w a D v f → Fuel (f a) D n v → ∀ j,
      ((E.map f).link j i).Has v → (recv P ((X.map f).get j)).Has v → Win P v) :
    Win P w := by
  have t := h.low l
  have b := prior_bound u x P i
  have g := b.arr (x i).1 P
  apply takeArg c ⟨g.recv P,by rw [recv_fee,arr_fee,X.small]; exact ⟨⟨trivial,trivial⟩,trivial⟩,
    by rw [recv_fee,arr_fee,X.small]; exact t.low (by decide : 8 ≤ 13)⟩ _ g
  · intro v y _ r
    apply Has.inst (F:=increments P E X)
      (d.cross y (t.low (by decide : 9 ≤ 13))) (x:=i) trivial
    simpa only [increments,Diagram.ident,RealName.ident] using r
  intro v f p r j
  rw [arr_move,prior_map] at j
  have o : Shift w a D v f := .inl p
  have h₁ := h.advance o
  have e := h₁.low l
  have x₁ := x.step o
  have u₁ := u.step o
  have b₁ := prior_bound u₁ x₁ P i
  have m₁ := m.miss_travel (.one o) h.2.2.1.lt (t.low (by decide))
  apply takeArg (pay_map r) ⟨b₁.recv P,⟨trivial,trivial⟩,e.low (by decide : 7 ≤ 13)⟩ _ b₁
  · intro v₁ y q z
    have o₁ : Shift v (f a) D v₁ id := .inr ⟨rfl,y⟩
    apply below_prior (u₁.later y.later) (x₁.later y.later) (h₁.advance o₁) l q z
    intro v₂ j₀ t₀ r₀ j₂ a₀ z₀
    apply body v₂ _ ((Travel.one o).comp ((Travel.one o₁).comp t₀)) r₀ j₂
    · rw [← Diagram.compose]; exact a₀
    rw [← RealName.compose]; exact z₀
  intro o₀ f₀ z _ w₁
  have y := j.pass z (by
    rw [arr_fee, show (X.get i).map f = (X.map f).get i from rfl,(X.map f).small]
    exact e.low (by decide : 7 ≤ 13))
  rw [arr_move] at y
  have k₁ := m₁.pass z (by rw [recv_fee,(X.map f).small]; exact e.low (by decide : 3 ≤ 13))
  rw [recv_move] at k₁
  exact y.apply w₁ k₁

#print axioms prior_failure

end

end Value

end Run

end OneY.WeakTR
