import OneYTruth.WeakTR.Contra

/-! The same argument is passed to the two quantified statements, including the real name at the new site. -/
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

theorem all_cost (s : Kind) (n) (ψ : Source.Form) :
    costOf (.all s n ψ) = costOf ψ + 3 := by
  unfold costOf
  change 3*(ψ.shape.depth+1)+4 = _
  omega

theorem Fragment.num (m : ℕ) (ih : Fragment P k φ ψ) : Fragment P k φ (.all .num m ψ) := by
  intro l σ i w a b τ h c u r
  have g := depth_body l
  rw [all_cost] at c
  have t := h.fitR l
  apply bind_all c (bound_num (label P ψ) h.swap.source m) t.2.1 t.2.2
  · intro v f p q j _ d
    have h₁ := h.pass p
    have u₁ := u.pass p (h.fitL l).2.2
    rw [part_map] at u₁
    simp only [famN,context_map] at d
    have x := h₁.atNum m j
    apply takeArg (ceiling_pass q) (x.lhs g) _ (x.fitL g).1
    · intro o e _ y
      exact Owns.num (σ:=contextAt P k φ (lift f σ) (f a) i (lift f τ)) (i:=m) (φ:=ψ)
        (u₁.cross e (h₁.fitL l).2.2) j y
    intro o s z v₀ e
    have r₀ : (recv P (partAt P k φ (lift f σ) (f b) i (putN (lift f τ) m j) ψ)).Has v := d
    have y := r₀.pass z (x.rhs g).2.2
    rw [recv_move,part_map] at y
    rw [part_map] at e
    exact ih g (x.pass z) ((ceiling_pass v₀).less (Nat.le_succ _)) e y
  intro v e _ d
  exact Has.send (r.cross e (h.rhs l).2.2) d

theorem Fragment.real (m : ℕ) (ih : Fragment P k φ ψ) : Fragment P k φ (.all .set m ψ) := by
  intro l σ i w a b τ h c u r
  have g := depth_body l
  rw [all_cost] at c
  have t := h.fitR l
  apply bind_all c (bound_real (label P ψ) h.swap.source m) t.2.1 t.2.2
  · intro v f p q X j d
    have h₁ := h.pass p
    have u₁ := u.pass p (h.fitL l).2.2
    rw [part_map] at u₁
    simp only [famR,context_map] at d
    change X.ok v.stop at j
    have x := h₁.atReal m j
    apply takeArg (ceiling_pass q) (x.lhs g) _ (x.fitL g).1
    · intro o e _ y
      exact Owns.real (σ:=contextAt P k φ (lift f σ) (f a) i (lift f τ)) (i:=m) (φ:=ψ)
        (u₁.cross e (h₁.fitL l).2.2) (j.later e.later) y
    intro o s z v₀ e
    have r₀ : (recv P (partAt P k φ (lift f σ) (f b) i (putR (lift f τ) m X) ψ)).Has v := d
    have y := r₀.pass z (x.rhs g).2.2
    rw [recv_move,part_map] at y
    rw [part_map] at e
    exact ih g (x.pass z) ((ceiling_pass v₀).less (Nat.le_succ _)) e y
  intro v e _ d
  exact Has.send (r.cross e (h.rhs l).2.2) d

#print axioms Fragment.num
#print axioms Fragment.real

end

end Value

end Run

end OneY.WeakTR
