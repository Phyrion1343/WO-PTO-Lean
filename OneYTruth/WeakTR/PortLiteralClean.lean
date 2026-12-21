import OneYTruth.WeakTR.PortLiteralFollow

/-! The initial run of threes is pinned to column zero. Anything to its right is protected by a gate at the start of the remaining basin. -/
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


def StripLow (S : ZeroY.Expr) (k : ℕ) :=
  Threes S k ∧ Basin S 0 k S.values.length

noncomputable def clean (m i k : ℕ) :=
  whole m i 0 k (Script.width m i) ∧ atHeight m i 0 = 0 ∧ atTop m i 0 = 1 ∧
    ∀ y < k, y = 0 ∨ atHeight m i y = 1 ∧ atTop m i y = 2 ∧ atPar m i 0 y = some 0

theorem clean_iff : clean m i k ↔ StripLow (expr m i) k := by
  unfold clean
  rw [whole_iff]
  constructor
  · rintro ⟨u,f,t,g⟩
    have l := u.1.trans_le u.2.1
    rw [atHeight_eq l] at f
    rw [atTop_eq l] at t
    refine ⟨⟨u.1,u.2.1,f,t,?_⟩,u⟩
    intro y a b
    have d := (g y b).resolve_left a.ne'
    have n := b.trans_le u.2.1
    rw [atHeight_eq n,atTop_eq n,atPar_eq n] at d
    exact ⟨f,t,Seed.Chip.of_top d.1 d.2.1 d.2.2 (by intros;omega)⟩
  rintro ⟨d,v⟩
  have n := d.pos.trans_le d.size
  rw [atHeight_eq n,atTop_eq n]
  refine ⟨v,d.root,d.tip,?_⟩
  intro y b
  rcases Nat.eq_zero_or_pos y with rfl|a
  · exact .inl rfl
  have g := d.leaf y a b
  have u := b.trans_le d.size
  rw [atHeight_eq u,atTop_eq u,atPar_eq u]
  exact .inr ⟨g.ht,g.tip,g.chip.bottom⟩

theorem Threes.empty (h : Threes S k) (l : S.values.length = k) : StripLow S k :=
  ⟨h,h.pos,h.size,le_rfl,fun _ t u => by omega⟩

theorem Threes.hold (h : Threes S k) (l : k ≤ last S) (g : k ≤ (expand S n).values.length) :
    Threes (expand S n) k := by
  have u := frozen S n
  have v := h.pos.trans_le l
  exact ⟨h.pos,g,(u.height v).symm.trans h.root,(u.topValue v).symm.trans h.tip,
    fun y a b => (h.leaf y a b).keep u (b.trans_le l)⟩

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
