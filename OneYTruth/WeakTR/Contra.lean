import OneYTruth.WeakTR.Fragment

/-! Implications exchange source and target on the input. The same cap pays both directions. -/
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

variable {χ : Source.Form}

theorem imp_cost (ψ χ : Source.Form) :
    costOf (ψ.imp χ) = max (costOf ψ) (costOf χ)+3 := by
  unfold costOf
  change 3*(max ψ.shape.depth χ.shape.depth+1)+4 = _
  omega

theorem Fragment.imp (left : Fragment P k φ ψ) (right : Fragment P k φ χ) :
    Fragment P k φ (.imp ψ χ) := by
  intro l σ i w a b τ h c u r
  have l₁ := depth_left l
  have l₂ := depth_right l
  rw [imp_cost] at c
  apply makeFun (A:=partAt P k φ σ b i τ ψ) (B:=partAt P k φ σ b i τ χ) c
    (h.fitR l) (h.fitR l₁).1 (h.fitR l₂).1
  · intro v f p q x y
    have h₁ := h.pass p
    have u₁ := u.pass p (h.fitL l).2.2
    rw [part_map] at u₁ x y
    have z := ceiling_pass q
    apply takeArg z (h₁.lhs l₂) _ (h₁.fitL l₂).1
    · intro o e t y₀
      have h₂ := h₁.cross e
      have u₂ : (partAt P k φ (lift f σ) (f a) i (lift f τ) (.imp ψ χ)).Has o :=
        u₁.cross e (h₁.fitL l).2.2
      have x₁ : (partAt P k φ (lift f σ) (f b) i (lift f τ) ψ).Has o :=
        x.cross e (h₁.fitR l₁).2.2
      apply takeArg t (h₂.lhs l₁) _ (h₂.fitL l₁).1
      · intro o₁ s t₁ x₂
        exact left l₁ (h₂.cross s).swap (swap_reserve (t₁.less (le_max_left _ _)))
          (x₁.cross s (h₂.fitR l₁).2.2) x₂
      intro o₁ g₁ s t₁ x₂
      rw [part_map] at x₂
      have u₃ := Has.pass u₂ s (h₂.fitL l).2.2
      rw [part_map] at u₃
      have y₁ := y₀.pass s (h₂.lhs l₂).2.2
      rw [recv_move,part_map] at y₁
      exact Has.apply u₃ x₂ y₁
    intro o g s t y₀
    rw [part_map] at y₀
    have y₁ := y.pass s (h₁.rhs l₂).2.2
    rw [recv_move,part_map] at y₁
    exact right l₂ (h₁.pass s) ((ceiling_pass t).less (by omega)) y₀ y₁
  intro v e _ d
  exact Has.send (r.cross e (h.rhs l).2.2) d

#print axioms Fragment.imp

end

end Value

end Run

end OneY.WeakTR
