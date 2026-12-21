import OneYTruth.WeakTR.PortRightTranslate

/-! Enumeration of the retained prefix and all positive copies, for every cut in the two layers. -/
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
def InTile (x u c b i : ℕ) := b ≤ c ∧ i < u ∧ (b = 0 ∨ x ≤ i)
def label (x u b i : ℕ) := if i < x then i else i+b*(u-x)

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {x u c b i k j : ℕ}

theorem label_value (t : InTile x u c b i) : label x u b i = i+b*(u-x) := by
  unfold label
  split
  · rcases t.2.2 with rfl|l
    · simp
    omega
  rfl

theorem label_lt (t : InTile x u c b i) :
    label x u b i < u+c*(u-x) := by
  rw [label_value t]
  exact Nat.add_lt_add_of_lt_of_le t.2.1 (Nat.mul_le_mul_right _ t.1)

theorem label_across (a : x < u) (t : InTile x u c b i) (r : InTile x u c k j)
    (l : b < k) : label x u b i < label x u k j := by
  rw [label_value t,label_value r]
  have e := Nat.mul_le_mul_right (u-x) (show b+1 ≤ k from l)
  rw [Nat.add_mul,one_mul] at e
  have := t.2.1
  rcases r.2.2 with h|h <;> omega

theorem label_order (a : x < u) (t : InTile x u c b i) (r : InTile x u c k j) :
    label x u b i < label x u k j ↔ b < k ∨ b = k ∧ i < j := by
  rcases lt_trichotomy b k with l|rfl|l
  · exact iff_of_true (label_across a t r l) (.inl l)
  · rw [label_value t,label_value r]
    omega
  have := label_across a r t l
  omega

theorem label_onto (a : x < u) (h : j < u+c*(u-x)) :
    ∃ b i, InTile x u c b i ∧ label x u b i = j := by
  induction c with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at h
    exact ⟨0,j,⟨le_rfl,h,.inl rfl⟩,by simp [label]⟩
  | succ c ih =>
    by_cases k : j < u+c*(u-x)
    · obtain ⟨b,i,t,r⟩ := ih k
      exact ⟨b,i,⟨t.1.trans (Nat.le_succ _),t.2⟩,r⟩
    let i := j-(c+1)*(u-x)
    have t : InTile x u (c+1) (c+1) i := by
      refine ⟨le_rfl,?_,.inr ?_⟩ <;> unfold i <;> rw [Nat.succ_mul] at * <;> omega
    exact ⟨_,_,t,(label_value t).trans (by unfold i;rw [Nat.succ_mul];omega)⟩

theorem relocate_label {m t K r : ℕ} (wd : Script.width m t = u+1)
    (pay : Script.atRoot m t = some (K,r,x)) :
    relocate m t b i = label x u b i := by
  simp [relocate,Script.jump,Script.rootCol,pay,wd,label]
end
#print axioms label_onto

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
