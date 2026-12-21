import OneYTruth.WeakTR.FailedSet

/-! Ordinary least-element axioms supply the height-twelve transfinite induction test. -/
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

theorem first_failure (h : Safe w a σ) (b : wellOrder.shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D 40 w) (d : Owns P w σ true wellOrder)
    (p : (progressive P (Diagram.read σ) X).Has w)
    (u : ((σ.real 1).get i).Has w) (y : (recv P (X.get i)).Has w) (e : X.ok w.stop) :
    Win P w := by
  apply d.bothY h c b
  intro v f t q _ y₁
  have h₁ := h.travel t
  have l₀ := h.low l
  have e₁ := e.travel t
  apply vacant (h₁.real 4 e₁) q (show 2 < D from by omega)
  intro o m z _ new s k
  have h₂ := h₁.advance s
  rw [Store.ident] at h₂
  have e₂ : (X.map f).ok m := by simpa [putR] using new.1 4
  have a₀ := (both_depth b).2
  have d₀ := y₁.move h₁ a₀ s
  rw [Store.ident] at d₀
  have a₁ := complement_ok P e₂ z.earlier
  apply Owns.atReal (φ:=minLaw) d₀ h₂ k a₀ _ a₁
  intro v₁ g t₁ q₁ r
  have tr := t.comp ((Travel.one s).comp (.one t₁))
  have p₀ := p.progress_travel tr h.2.2.1.lt (l₀.low (by decide))
  have u₀ := u.get_travel tr h.2.2.1.lt (l₀.low (by decide))
  have y₀ := y.miss_travel tr h.2.2.1.lt (l₀.low (by decide))
  simp only [comp_id,← Diagram.compose,← RealName.compose] at p₀ u₀ y₀
  apply failure ((h₂.advance t₁).real _ (a₁.step t₁)) (depth_body a₀) l q₁ r _ _ y₀
    (z.move t₁) (e₂.shift t₁.mono)
  · simp [putR,complement_map]
  · simpa only [Diagram.read,putR,lift,comp_apply,update_of_ne (by decide : (1 : ℕ) ≠ 3),
      update_of_ne (by decide : (2 : ℕ) ≠ 3),Diagram.map] using p₀
  · simpa only [putR,lift,comp_apply,update_of_ne (by decide : (1 : ℕ) ≠ 3)] using u₀

theorem any_failure (h : Safe w a σ) (b : wellOrder.shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D 44 w) (d : Owns P w σ true wellOrder)
    (p : (progressive P (Diagram.read σ) X).Has w)
    (y : (recv P (X.get i)).Has w) (e : X.ok w.stop) : Win P w := by
  apply prior_failure (read_ok h.1) e h l c p y
  intro v f t q j u₁ y₁
  exact first_failure (h.travel t) b l q (d.travel h b t)
    (p.progress_travel t h.2.2.1.lt ((h.low l).low (by decide))) (Diagram.link_has.mp u₁).1
    y₁ (e.travel t)

theorem test_admissible (h : Safe w a σ) (b : wellOrder.shape.depth ≤ D) (l : 6 ≤ D)
    (c : Fuel a D 47 w) (d : Owns P w σ true wellOrder)
    (q : (recv P (indAll P (Diagram.read σ))).Has w) : Win P w := by
  have e := read_ok h.1
  have f₀ : (indTests P (Diagram.read σ)).Bound w.stop := by
    refine ⟨fun _ _ _ => rfl,?_⟩
    intro f g m
    simp only [indTests,e.fixed m]
  have l₀ := h.low l
  apply bind_all c f₀ (by exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩)
    (l₀.low (by decide : 12 ≤ 13))
  · intro v f t q₁ X e₁ y₁
    change X.ok v.stop at e₁
    have s : Shift w a D v f := .inl t
    have h₁ := h.advance s
    have b₁ := progressive_bound (e.step s) e₁ P
    have b₂ : (items X).Bound v.stop := by
      refine ⟨fun _ _ _ => rfl,?_⟩
      intro f g m
      simp only [items,show X.map f = X.map g from RealName.sort.support e₁ m]
    have b₃ := Family.closed b₂ P
    have l₁ := h₁.low l
    apply makeFun (pay_map q₁) ⟨b₁.arr b₃ P,by exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩,
      l₁.low (by decide : 10 ≤ 13)⟩ b₁ b₃
    · intro o g u q₂ p y₂
      have s₁ : Shift v (f a) D o g := .inl u
      have h₂ := h₁.advance s₁
      have e₂ := RealName.ok.step e₁ s₁
      rw [progressive_map] at p
      change (recv P ((itemAll P X).map g)).Has o at y₂
      rw [item_map] at y₂
      have j : (items (X.map g)).Bound o.stop := by
        refine ⟨fun _ _ _ => rfl,?_⟩
        intro f g₀ m
        simp only [items, show (X.map g).map f = (X.map g).map g₀ from
          RealName.sort.support e₂ m]
      have z := h₂.low l
      apply bind_all (pay_map q₂) j trivial (z.low (by decide : 4 ≤ 13))
      · intro o₁ r a₁ q₃ i _ y₃
        have s₂ : Shift o (g (f a)) D o₁ r := .inl a₁
        exact any_failure (h₂.advance s₂) b l (pay_map q₃)
          (((d.move h b s).move h₁ b s₁).move h₂ b s₂)
          (p.progress_travel (.one s₂) h₂.2.2.1.lt (z.low (by decide))) y₃ (e₂.step s₂)
      intro o₁ r _ t₃
      exact Has.send (y₂.cross r (z.low (by decide : 5 ≤ 13))) t₃
    intro o g _ u
    exact Has.send (y₁.cross g (l₁.low (by decide : 11 ≤ 13))) u
  intro v t _ u
  exact Has.send (q.cross t l₀) u

#print axioms test_admissible

end

end Value

end Run

end OneY.WeakTR
