import OneYTruth.WeakTR.PortPacketInduction

/-! Base case, and the only two locked moves at the last exit. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem slot_next (A : Numbers B) (i : ℕ) : Register.Later (slot A i) (slot A (i+1)) :=
  ⟨(slot_lt A i (i+1)).mpr (by omega),fun _ => (SetTree.successor _ _ _).mp⟩

variable (cfg : Formed k₀ b c w g t p₀ f l₀)
include cfg

theorem Formed.no_split (ex : Exposed (slot A (length k₀)) p₀ l₀ x m) : False := by
  obtain ⟨_,a,u,_⟩ := ex
  obtain ⟨_,q⟩ := a
  have n := cfg.marks.total.domain q
  have r := MarkAt.unique cfg.marks.unique (show MarkAt l₀ x m from ⟨_,q⟩) (cfg.empty n)
  exact SetTree.irrefl _ (r ▸ u)

theorem Formed.last (step : LockedPlay J b (Diagram (slot A (length k₀)) p₀ f l₀) y) :
    slot A (3*k₀) ≠ zero A ∧ Bare (slot A (length k₀)) p₀ l₀ (slot A (3*k₀)) ∧
    (BareMove (tag₁ A) (slot A (length k₀)) p₀ f l₀ (slot A (3*k₀)) y ∨
      Act J (tag₁ A) b p₀ f l₀ (slot A (3*k₀)) y) := by
  rcases (RunMove.unpack.mp step).2.2 with ⟨_,_,_,_,ex,_⟩|⟨i,tip,ne,r⟩
  · exact (cfg.no_split ex).elim
  obtain rfl := before_eq tip.1 (slot_next A (3*k₀))
  exact ⟨fun u => ne ⟨rfl,u⟩,tip,r⟩

theorem Formed.first_move (step : LockedPlay J b (Diagram (slot A (length k₀)) p₀ f l₀) y) :
    Erase p₀ f l₀ (slot A (3*k₀)) y ∨ ∃ m, IsOrd m ∧ Delta p₀ f l₀ (slot A (3*k₀)) m y := by
  obtain ⟨ne,_,r⟩ := cfg.last step
  have n : 3*k₀ < length k₀ := Nat.lt_succ_self _
  have nz : 3*k₀ ≠ 0 := fun h => ne (congrArg (slot A) h)
  have t := cfg.exit n nz (by omega)
  rcases r with (r|⟨_,_,_,_,pay,h,u,_⟩|⟨_,_,fire,_⟩|⟨_,r⟩)|⟨_,_,_,_,_,_,_,read,_⟩
  · exact .inl r
  · rcases pay with ((⟨k,_⟩|⟨k,_⟩)|⟨_,rfl⟩)
    · exact (Ordinary.off_exit cfg.marks.unique (.inl k) t.1 rfl).elim
    · exact (Ordinary.off_exit cfg.marks.unique (.inr k) t.1 rfl).elim
    exact (u ⟨rfl,(cfg.columns.edge (numeral_ord _ _) cfg.high h).2.2.1,rfl⟩).elim
  · rcases fire.2.1.chip with q|q <;>
      exact (tag₁₂ A (pair_split (q.unique cfg.marks.unique t.1)).1).elim
  · exact .inr r
  rcases read with ⟨k,_⟩|⟨k,_⟩
  · exact (Ordinary.off_exit cfg.marks.unique (.inl k) t.1 rfl).elim
  exact (Ordinary.off_exit cfg.marks.unique (.inr k) t.1 rfl).elim
end

theorem locked_zero (A : Numbers B) : LockedAssertion s A 0 := by
  rintro _ _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,rfl,cfg⟩ bad
  obtain ⟨_,r,_⟩ := bad.move s
  exact (cfg.last r).1 rfl

#print axioms locked_zero
#print axioms Formed.first_move

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
