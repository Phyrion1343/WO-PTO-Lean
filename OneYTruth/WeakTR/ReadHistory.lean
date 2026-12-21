import OneYTruth.WeakTR.StageNames

/-! The section at stage i represents precisely the strict history. All three conjuncts are checked. -/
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

abbrev earlierRow := (bit 1 1).both (arc.both (occ 1 1 0))
abbrev earlierEq := (occ 0 1 0).iff earlierRow

def CorrectHistory (P : Presentation) (σ : Store) :=
  denote P σ (occ 0 1 0) = guardedPair (Diagram.read σ) (σ.num 1) (σ.num 0)
    (denote P σ (occ 1 1 0))

theorem CorrectHistory.lifted (h : CorrectHistory P σ) (f) : CorrectHistory P (lift f σ) := by
  unfold CorrectHistory
  rw [← denote_move,h,pair_map,denote_move,read_lift]
  rfl

theorem restriction_correct (σ : Store) (Z : ClassName) (P : Presentation) (i j) (X : RealName) :
    CorrectHistory P (putR (putN (placed σ Z i) 1 j) 0 X) := by
  simp only [CorrectHistory,denote,occ,label,atom,putR,placed,stage,putC,putN,update_self,
    update_of_ne (by decide : (1 : ℕ) ≠ 0),update_of_ne (by decide : (0 : ℕ) ≠ 1),
    restrictTo,Diagram.ident]
  simp [Diagram.read]

theorem history_to (h : Safe w a σ) (l : 6 ≤ D) (b : earlierRow.shape.depth ≤ D)
    (c : Fuel a D 24 w) (p : CorrectHistory P σ)
    (t : Owns P w σ true (occ 0 1 0)) (d : Owns P w σ false earlierRow) : Win P w := by
  apply d.bothN h c b
  · intro v f r _ q
    have x : (denote P (lift f σ) (occ 0 1 0)).Has v :=
      t.travel h (Nat.zero_le _) r
    rw [p.lifted] at x
    exact Has.send q (Diagram.link_has.mp (pair_has.mp x).1).1
  intro v f r c₁ q
  have h₁ := h.travel r
  have d₁ := (both_depth b).2
  apply q.bothN h₁ c₁ d₁
  · intro v₁ g s c₂ q₁
    have x : (denote P (lift g (lift f σ)) (occ 0 1 0)).Has v₁ :=
      (t.travel h (Nat.zero_le _) r).travel h₁ (Nat.zero_le _) s
    rw [(p.lifted f).lifted] at x
    exact q₁.pack (h₁.travel s) c₂ (both_depth d₁).1 l (Diagram.link_has.mp (pair_has.mp x).1).2
  intro v₁ g s _ q₁
  have x : (denote P (lift g (lift f σ)) (occ 0 1 0)).Has v₁ :=
    (t.travel h (Nat.zero_le _) r).travel h₁ (Nat.zero_le _) s
  rw [(p.lifted f).lifted] at x
  exact Has.send q₁ (pair_has.mp x).2

theorem history_from (h : Safe w a σ) (b : earlierRow.shape.depth ≤ D)
    (c : Fuel a D 15 w) (p : CorrectHistory P σ)
    (d : Owns P w σ true earlierRow) (t : Owns P w σ false (occ 0 1 0)) : Win P w := by
  apply d.bothY h c b
  intro v f r c₁ m q
  have h₁ := h.travel r
  have d₁ := (both_depth b).2
  apply q.bothY h₁ c₁ d₁
  intro o g s c₂ e z
  have h₂ := h₁.travel s
  apply e.unpack h₂ c₂ (both_depth d₁).1
  intro u j t₁ _ k
  have x : (recv P (denote P (lift j (lift g (lift f σ))) (occ 0 1 0))).Has u :=
    ((t.travel h (Nat.zero_le _) r).travel h₁ (Nat.zero_le _) s).travel h₂ (Nat.zero_le _) t₁
  rw [((p.lifted f).lifted g).lifted] at x
  have y := (m.travel h₁ (Nat.zero_le _) s).travel h₂ (Nat.zero_le _) t₁
  exact x.send (pair_has.mpr ⟨Diagram.link_has.mpr ⟨y,k⟩,z.travel h₂ (Nat.zero_le _) t₁⟩)

theorem history_valid (h : Safe w a (placed σ Z i)) (b : history.shape.depth ≤ D)
    (l : 6 ≤ D) (c : Fuel a D 32 w)
    (d : Owns P w (placed σ Z i) false history) : Win P w := by
  apply d.denyNum h c b
  intro v f s c₁ j d₁
  have h₁ := (h.advance s).num 1 j
  apply d₁.denyReal h₁ c₁ (depth_body b)
  intro o g r c₂ X y d₂
  have h₂ := (h₁.advance r).real 0 y
  have b₀ : earlierEq.shape.depth ≤ D := depth_body (depth_body b)
  have b₁ := (iff_depth b₀).2
  have p : CorrectHistory P (putR (lift g (putN (lift f (placed σ Z i)) 1 j)) 0 X) := by
    rw [liftN,placed_map,placed_map]
    exact restriction_correct _ _ _ _ _ _
  apply d₂.iffN h₂ c₂ b₀
  · intro u t z c₃ x q
    exact history_to (h₂.travel z) l b₁ c₃ (p.lifted t) x q
  intro u t z c₃ x q
  exact history_from (h₂.travel z) b₁ (c₃.lower (by decide)) (p.lifted t) x q

#print axioms history_valid

end

end Value

end Run

end OneY.WeakTR
