import OneYTruth.WeakTR.PortRightCut

/-! The numerical copy map, including the fixed columns to the left of the cut. -/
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
noncomputable def relocate (m i k x : ℕ) :=
  if x < Script.rootCol m i then x else x + Script.jump m i k

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem relocate_pr (m : ℕ) :
    Primrec₂ (fun t x : ℕ => relocate m t.unpair.1 t.unpair.2 x) := by
  let a := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ)))
  let b := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ)))
  exact Primrec₂.mk (Primrec.ite (Primrec.nat_lt.comp Primrec.snd ((Script.rootCol_pr m).comp a))
    Primrec.snd (Primrec.nat_add.comp Primrec.snd ((Script.jump_pr m).comp a b)))

noncomputable def moveNo (m : ℕ) := build₂ ht₀ (relocate_pr m)
noncomputable def moveTo (A : Numbers B) (m : ℕ) (i k x : N) :=
  (moveNo ht₀ m).eval A (A.raw.pair i k) x

noncomputable def shiftTerm {a b c : (ℕ → ℕ) → ℕ} {u v w : (ℕ → N) → N}
    (i : TermAt B a u) (k : TermAt B b v) (x : TermAt B c w) (A : Numbers B) (m : ℕ) :
    TermAt B (fun σ => relocate m (a σ) (b σ) (c σ))
      (fun σ => moveTo ht₀ A m (u σ) (v σ) (w σ)) := by
  simpa only [Nat.unpair_pair,moveTo] using (i.zip k A).call x (moveNo ht₀ m) A

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem relocate_eq {i k r y : ℕ} (h : Hit (Script.expr M i) k r y) (b x : ℕ) :
    relocate M i b x = column h b x := by
  have l := Seed.left_of_hit h
  have n : 0 < Script.width M i := by unfold Script.width; unfold Seed.last at l; omega
  have p : Script.rootCol M i = y := by rw [Script.rootCol,(Script.atRoot_iff n).mpr h]; rfl
  unfold relocate Script.jump
  rw [p]
  split
  next h' => exact ((cut h).parentCopy_good _ h').symm
  next h' => exact ((cut h).parentCopy_bad _ (not_lt.mp h')).symm

#print axioms relocate_eq

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
