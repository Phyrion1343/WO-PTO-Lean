import OneYTruth.WeakTR.PortPacketLayout

/-! The two carriers and the empty terminal leaf have their actual owner. -/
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

variable (cfg : Formed k₀ b c w g t p₀ f l₀)
include cfg

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Formed.viaF {i : ℕ} (n : i < length k₀) (h : i % 3 = 1) :
    Kind l₀ (slot A i) (chipF A) ∧ ViaF (lookup p₀) l₀ (slot A i) (zero A) := by
  have l := cfg.marks.get (Nat.zero_le _) n
  have e := cfg.parent.get (show 1 ≤ i by omega) n
  simp only [data,role,if_neg (show i ≠ 0 by omega),if_pos h] at l
  rw [Packets.parent,if_pos h] at e
  exact ⟨⟨_,l⟩,e,cfg.normal⟩

theorem Formed.viaG {i : ℕ} (n : i < length k₀) (h : i % 3 = 2) :
    Kind l₀ (slot A i) (chipG A) ∧ ViaG (lookup p₀) l₀ (slot A i) (zero A) := by
  have l := cfg.marks.get (Nat.zero_le _) n
  have e := cfg.parent.get (show 1 ≤ i by omega) n
  have ne : i % 3 ≠ 1 := by omega
  simp only [data,role,if_neg (show i ≠ 0 by omega),if_neg ne,if_pos h] at l
  rw [Packets.parent,if_neg ne] at e
  exact ⟨⟨_,l⟩,_,e,cfg.viaF (by omega) (by omega)⟩

theorem Formed.exit {i : ℕ} (n : i < length k₀) (m : i ≠ 0) (h : i % 3 = 0) :
    Exit (lookup p₀) (slot A (length k₀)) f l₀ (slot A i) := by
  have l := cfg.marks.get (Nat.zero_le _) n
  have e := cfg.parent.get (show 1 ≤ i by omega) n
  have u := cfg.words.get (Nat.zero_le _) n
  have ne : i % 3 ≠ 1 := by omega
  simp only [data,role,if_neg m,if_neg ne,if_neg (show i % 3 ≠ 2 by omega)] at l
  rw [Packets.parent,if_neg ne] at e
  rw [letter,if_neg m,if_pos h] at u
  exact ⟨⟨_,l⟩,⟨_,l⟩,cfg.parent.leaf h (by omega),⟨_,u,cfg.tip.1⟩,zero A,
    ⟨_,e,cfg.viaG (by omega) (by omega)⟩,filled cfg.words.total u cfg.tip⟩

theorem Formed.points (i : Obj A) (n : mem i (slot A (length k₀))) :
    Point (lookup p₀) (slot A (length k₀)) f l₀ i := by
  obtain ⟨j,k,rfl⟩ := (below_slot _ _ _).mp n
  by_cases z : j = 0
  · subst j
    exact .inl ⟨cfg.normal,_,⟨_,cfg.root,cfg.word⟩,cfg.pos⟩
  by_cases h : j % 3 = 0
  · exact .inr (.inr (.inr (cfg.exit k z h)))
  refine .inr (.inr (.inl ⟨_,_,?_,cfg.height,cfg.chip k h⟩))
  by_cases l : j % 3 = 1
  · exact .inl (cfg.viaF k l)
  exact .inr (cfg.viaG k (by omega))
end

omit [Nonempty N] [Nonempty R] in
theorem Formed.frame : Frame (slot A (length k₀)) p₀ f l₀ :=
  make_frame s cfg.parent cfg.columns cfg.high cfg.marks.total
    (.inl ⟨cfg.normal,cfg.height⟩) cfg.points

#print axioms Formed.frame

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
