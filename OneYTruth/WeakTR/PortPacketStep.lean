import OneYTruth.WeakTR.PortPacketRemainder

/-! §4.1. Reduction to a remainder with k sleeping groups and the last f,g. -/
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

def Remaining (k : ℕ) (b x : Obj A) :=
  ∃ c w g t m p f l, x = Diagram (slot A (tailSize k)) p f l ∧
    Remainder k b c w g t m p f l

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Formed.remainder (cfg : Formed (k₀+1) b c w g t p₀ f l₀)
    (h : StandardHead b w)
    (step : LockedPlay J b (Diagram (slot A (length (k₀+1))) p₀ f l₀) y) :
    Remaining k₀ b y := by
  obtain ⟨tgt,src,_⟩ := RunMove.unpack.mp step
  have r := cfg.first_move step
  have u := (cfg.last step).2.1
  have lim : tailSize k₀ ≤ length (k₀+1) := by unfold tailSize length; omega
  have eq : 3*(k₀+1) = tailSize k₀ := by unfold tailSize; omega
  rw [eq] at r u
  rcases r with ⟨_,_,_,rfl,p,q,v⟩|⟨m,o,_,_,_,rfl,p,q,v⟩
  · exact ⟨_,_,_,_,zero A,_,_,_,rfl,h,cfg.pos,cfg.high,cfg.next,zero_ord _,
      cfg.chips,cfg.tip,cfg.parent.take p lim,cfg.words.take q lim,
      cfg.after src u (.inl ⟨rfl,v⟩) (Framed.unpack.mp tgt).data⟩
  exact ⟨_,_,_,_,m,_,_,_,rfl,h,cfg.pos,cfg.high,cfg.next,o,
    cfg.chips,cfg.tip,cfg.parent.take p lim,cfg.words.take q lim,
    cfg.after src u (.inr v) (Framed.unpack.mp tgt).data⟩

theorem locked_step (k : ℕ) (rest : ∀ {a : Obj A} {J : Class₂ A}, Directory s a J →
    ∀ b x, mem b a → Remaining k b x → ¬ Bad (LockedPlay J b) x) :
    LockedAssertion s A (k+1) := by
  rintro _ _ bk _ _ _ ba h ⟨_,_,_,_,_,_,rfl,cfg⟩ bad
  obtain ⟨_,v,u⟩ := bad.move s
  exact rest bk _ _ ba (cfg.remainder h v) u

#print axioms locked_step

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
