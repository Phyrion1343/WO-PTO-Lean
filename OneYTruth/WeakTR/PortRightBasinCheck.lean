import OneYTruth.WeakTR.PortRightBasinHeat

/-! A bounded test for whole gate strings at arbitrary positions in a script. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}

noncomputable def whole (m i x a b : ℕ) :=
  x < a ∧ a ≤ b ∧ b ≤ Script.width m i ∧ ∀ y < b, y < a ∨
    (Script.atHeight m i y = 1 ∧ Script.atTop m i y = 1 ∧ Script.atPar m i 0 y = some x) ∨
    localRef a (Script.atPar m i 0 y) ≠ none

theorem whole_iff : whole m i x a b ↔ Basin (Script.expr m i) x a b := by
  have h (o : Option ℕ) : localRef a o ≠ none ↔ ∃ z, a ≤ z ∧ o = some z := by
    cases o with
    | none => simp [localRef]
    | some v =>
      by_cases h : v < a <;> simp [localRef,h]
      omega
  constructor
  · rintro ⟨l,u,w,d⟩
    refine ⟨l,u,w,?_⟩
    intro y g t
    have p := (d y t).resolve_left g.not_gt
    rw [atHeight_eq (t.trans_le w),atTop_eq (t.trans_le w),atPar_eq (t.trans_le w),h] at p
    exact p.imp_left (fun ⟨z,q,e⟩ => ⟨⟨z,q⟩,e⟩)
  rintro ⟨l,u,w,d⟩
  refine ⟨l,u,w,?_⟩
  intro y t
  rcases lt_or_ge y a with g|g
  · exact .inl g
  have v : y < Script.width m i := t.trans_le w
  rw [atHeight_eq v,atTop_eq v,atPar_eq v,h]
  exact .inr ((d y g t).imp_left fun ⟨z,q⟩ => ⟨z.height,z.tip,q⟩)

variable {α : Type} [Primcodable α]
theorem whole_pr {i x a b : α → ℕ} (m : ℕ) (u : Primrec i) (v : Primrec x)
    (d : Primrec a) (e : Primrec b) :
    PrimrecPred fun t => whole m (i t) (x t) (a t) (b t) := by
  refine (Primrec.nat_lt.comp v d).and ((Primrec.nat_le.comp d e).and
    ((Primrec.nat_le.comp e ((width_pr m).comp u)).and (all_lt_pr e ?_)))
  have f := @Primrec.fst α ℕ _ _
  have z := @Primrec.snd α ℕ _ _
  have p := atPar_pr m (u.comp f) (Primrec.const 0) z
  exact (Primrec.nat_lt.comp z (d.comp f)).or
    (((Primrec.eq.comp ((atHeight_pr m).comp (u.comp f) z) (Primrec.const 1)).and
      ((Primrec.eq.comp ((atTop_pr m).comp (u.comp f) z) (Primrec.const 1)).and
      (Primrec.eq.comp p (Primrec.option_some.comp (v.comp f))))).or
      (Primrec.eq.comp (clip_pr (d.comp f) p) (Primrec.const none)).not)

#print axioms whole_iff
#print axioms whole_pr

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
