import OneYTruth.WeakTR.PortPacketTrim

/-! Initialize the sleeping groups, excluding the last two active carriers. -/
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

theorem start_nap (ep : Edges m'₀ p₀) (lim : 3*k₀ < m'₀)
    (lab : ∀ i, 0 < i → i ≤ 3*k₀ → lookup l₀ (slot A i) (data A i)) :
    Nap p₀ l₀ (zero A) k₀ (slot A (3*k₀)) := by
  induction k₀ with
  | zero => rfl
  | succ n ih =>
    have old := ih (by omega) (fun i h l => lab i h (by omega))
    have f₀ := lab (3*n+1) (by omega) (by omega)
    have g₀ := lab (3*n+2) (by omega) (by omega)
    have t₀ := lab (3*n+3) (by omega) (by omega)
    have p := ep.get (show 1 ≤ 3*n+1 by omega) (by omega)
    have q := ep.get (show 1 ≤ 3*n+2 by omega) (by omega)
    have r := ep.get (show 1 ≤ 3*n+3 by omega) (by omega)
    simp only [data,role,if_neg (show 3*n+1 ≠ 0 by omega),
      if_pos (show (3*n+1) % 3 = 1 by omega)] at f₀
    simp only [data,role,if_neg (show 3*n+2 ≠ 0 by omega),
      if_neg (show (3*n+2) % 3 ≠ 1 by omega),if_pos (show (3*n+2) % 3 = 2 by omega)] at g₀
    simp only [data,role,if_neg (show 3*n+3 ≠ 0 by omega),
      if_neg (show (3*n+3) % 3 ≠ 1 by omega),if_neg (show (3*n+3) % 3 ≠ 2 by omega)] at t₀
    rw [Packets.parent,if_pos (show (3*n+1) % 3 = 1 by omega)] at p
    rw [Packets.parent,if_neg (show (3*n+2) % 3 ≠ 1 by omega)] at q
    rw [Packets.parent,if_neg (show (3*n+3) % 3 ≠ 1 by omega)] at r
    rw [Nat.mul_succ]
    exact ⟨_,_,_,old,slot_next A (3*n),slot_next A (3*n+1),slot_next A (3*n+2),
      p,q,r,f₀,g₀,t₀⟩

theorem Remainder.sleep (cfg : Remainder k₀ b c w g t m p₀ f l₀) :
    Sleeping (slot A (tailSize k₀)) p₀ l₀ (zero A) k₀ (slot A (3*k₀)) := by
  have lim : 3*k₀ < tailSize k₀ := by unfold tailSize; omega
  refine ⟨(slot_lt _ _ _).mpr lim,start_nap cfg.parent lim ?_,?_⟩
  · intro i _ h
    have l := cfg.marks.get (Nat.zero_le i) (by omega)
    rw [marked,if_neg (show i ≠ lastG k₀ by unfold lastG; omega)] at l
    exact l
  intro i j _ l p q
  obtain ⟨n,_,t,rfl,rfl⟩ := cfg.parent.read.mp p
  have u := (slot_lt _ _ _).mp l
  unfold tailSize at t
  unfold Packets.parent at q
  split at q
  · exact SetTree.irrefl _ q.1
  have v := (Local.Diagram.slot_le A (n-1) (3*k₀)).mp q.2
  omega
end

#print axioms Remainder.sleep

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
