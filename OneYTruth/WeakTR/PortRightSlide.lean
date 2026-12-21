import OneYTruth.WeakTR.PortRightSum

/-! A raised row moves by the copy index. Inserted rows read the pivot row. -/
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

theorem shift_sum (A : Numbers B) (r k i : N) (h : ¬B.test lessIndex i r) :
    ShiftRow (num A r) (num A k) (num A i) (num A ((addNo ht₀).eval A i k)) := by
  obtain ⟨n,rfl⟩ := add_diff ht₀ A _ _ h
  rw [interchange ht₀ A r n k]
  exact .inr ⟨_,_,add_plus s ht₀ A _ _,numeral_ord _ _,add_plus s ht₀ A _ _,add_plus s ht₀ A _ _⟩

def RowFrom (A : Numbers B) (r k i j : N) :=
  (B.test lessIndex i r ∧ i = j) ∨
  (¬B.test lessIndex i r ∧ (addNo ht₀).eval A i k = j) ∨
  (i = r ∧ ¬B.test lessIndex j r ∧ B.test lessIndex j ((addNo ht₀).eval A r k))

theorem slide_num (A : Numbers B) (r k i j : N)
    (q : Slide (num A r) (num A k) (num A i) (num A j)) : RowFrom ht₀ A r k i j := by
  rcases q with h|⟨p,t⟩
  · by_cases u : B.test lessIndex i r
    · have a := ShiftRow.single s (numeral_ord A k) (.inl ⟨(SetTree.lt_num _ _ _).mpr u,rfl⟩) h
      exact .inl ⟨u,SetTree.injective A a⟩
    exact .inr (.inl ⟨u,SetTree.injective A
      (ShiftRow.single s (numeral_ord A k) (shift_sum s ht₀ A r k i u) h)⟩)
  obtain ⟨l,m⟩ := (insert_iff s (numeral_ord A k) (add_plus s ht₀ A r k)).mp t
  exact .inr (.inr ⟨SetTree.injective A p,(le_num _ _ _).mp l,(SetTree.lt_num _ _ _).mp m⟩)

theorem plusNum (A : Numbers B) {u : Obj A} (r k : N) (p : Plus (num A r) (num A k) u) :
    num A ((addNo ht₀).eval A r k) = u :=
  (add_plus s ht₀ A _ _).unique s (numeral_ord _ _) p

#print axioms slide_num

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
