import OneYTruth.WeakTR.PortRightHotStats

/-! The parents of a rising column are read from its translated row or a reference row. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

open Numeric PairPTO PairPTO.Native
section
omit s [Nonempty R] [Nonempty O]
variable (A : Numbers B)
set_option maxHeartbeats 3600000

omit [Nonempty N] in
theorem row_select {r b d f : ℕ} (g :
    (d < r ∧ d = f) ∨ (¬d < r ∧ d + b = f) ∨
    (d = r ∧ ¬f < r ∧ f < r + b)) : Seed.sourceRow r b f = d := by
  unfold Seed.sourceRow
  split <;> omega

theorem hot_parent (m : ℕ) (ι j r x u b i : N)
    (st : B.test (stepIndex m) ι j) (wd : (widthNo ht₀ m).app ι = A.raw.S u)
    (pay : Script.Internal.Pays A m ι (atNum A 1) A.raw.zero x)
    (ht : (heightNo ht₀ m).eval A ι x = r)
    (pos : B.test lessIndex A.raw.zero r)
    (bk : ¬ B.test lessIndex ((countNo ht₀ m).app j) b)
    (l : B.test lessIndex i u) (d f y : N)
    (ne : i ≠ x) (warm : i = x ∨ Ascends A m ι r x i)
    (row : RowFrom ht₀ A r b d f) (edge : Parent A m ι d i y) :
    Parent A m j f (moveTo ht₀ A m ι b i) (moveTo ht₀ A m ι b y) := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let V6 := variableAt B 6
  let V7 := variableAt B 7
  let V8 := variableAt B 8
  let V9 := variableAt B 9
  let test₀ := ((V0.rel V1 (stepIndex m)).imp (((V0.use (widthNo ht₀ m)).eq (V4.succ A)).imp ((V0.pays (constAt A 1) (nullAt A) V3 A m).imp (((V0.call V3 (heightNo ht₀ m) A).eq V2).imp (((nullAt A).lt V2).imp (((V1.use (countNo ht₀ m)).lt V5).not.imp ((V6.lt V4).imp ((V6.eq V3).not.imp (((V6.eq V3).or (ascendsTerm V0 V2 V3 V6 A m)).imp ((((V7.lt V2).and (V7.eq V8)).or (((V7.lt V2).not.and ((V7.call V5 (addNo ht₀) A).eq V8)).or ((V7.eq V2).and ((V8.lt V2).not.and (V8.lt (V2.call V5 (addNo ht₀) A)))))).imp ((V0.parent V7 V6 V9 A m).imp (V1.parent V8 (shiftTerm ht₀ V0 V5 V6 A m) (shiftTerm ht₀ V0 V5 V9 A m) A m))))))))))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then j else if n = 2 then r else if n = 3 then x else if n = 4 then u else if n = 5 then b else if n = 6 then i else if n = 7 then d else if n = 8 then f else y
  refine test₀.send ht₀ ?_ τ st wd pay ht pos bk l ne warm row edge
  intro σ e n p a q t v ne warm row edge
  rw [step_std] at e
  change Script.Child m (σ 0) (σ 1) at e
  change Script.width m (σ 0) = (σ 4)+1 at n
  change Script.atRoot m (σ 0) = some (1,0,(σ 3)) at p
  change Script.atHeight m (σ 0) (σ 3) = (σ 2) at a
  change 0 < (σ 2) at q
  change ¬Script.digit m (σ 1) < (σ 5) at t
  change (σ 6) < (σ 4) at v
  have g := (Script.atRoot_iff (by omega : 0 < Script.width m (σ 0))).mp p
  have w : (σ 4) = Seed.last (Script.expr m (σ 0)) := by unfold Seed.last; rw [← Script.width,n];omega
  have l : (σ 6) < Seed.last (Script.expr m (σ 0)) := w ▸ v
  have y : (σ 6) < Script.width m (σ 0) := by omega
  have z : (σ 3) < Seed.last (Script.expr m (σ 0)) := Seed.left_of_hit g
  rw [Script.atHeight_eq (by omega : (σ 3) < Script.width m (σ 0))] at a
  obtain ⟨p₀,h⟩ := ((Script.shape m (σ 0)).lift g).hot_of_pos (a.symm ▸ q)
  rw [a] at h
  have z₀ : relocate m (σ 0) (σ 5) (σ 6) < Script.width m (σ 1) := by
    rw [relocate_eq h.hit,Script.width,(Script.expr_step e).2]
    exact h.in_range (not_lt.mp t) l
  change ((σ 7) < (σ 2) ∧ (σ 7) = (σ 8)) ∨ (¬(σ 7) < (σ 2) ∧ (σ 7) + (σ 5) = (σ 8)) ∨
    ((σ 7) = (σ 2) ∧ ¬(σ 8) < (σ 2) ∧ (σ 8) < (σ 2) + (σ 5)) at row
  have qr := row_select row
  change (σ 6) ≠ (σ 3) at ne
  change (σ 6) = (σ 3) ∨ Script.reaches m (σ 0) (σ 2) (σ 3) (σ 6) at warm
  rw [Script.reaches_iff y] at warm
  have greater := (warm.resolve_left ne).lt
  have cone : h.ctx.InCone (σ 6) := h.cone_iff.mpr (by unfold Seed.full;rw [a];exact warm)
  change Script.atPar m (σ 0) (σ 7) (σ 6) = some (σ 9) at edge
  change Script.atPar m (σ 1) (σ 8) (relocate m (σ 0) (σ 5) (σ 6)) = some (relocate m (σ 0) (σ 5) (σ 9))
  rw [Script.atPar_eq y] at edge
  rw [Script.atPar_eq z₀,(Script.expr_step e).2,relocate_eq h.hit,relocate_eq h.hit]
  exact (h.reference_row (not_lt.mp t) greater l.le (fun e => (l.ne e).elim) cone (σ 8)).trans
    (by rw [qr,edge];rfl)
#print axioms hot_parent

end

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
