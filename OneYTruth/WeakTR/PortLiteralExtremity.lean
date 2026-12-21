import OneYTruth.WeakTR.PortLiteralSplit

/-! At a split compare the last surviving block with the actual zero child and retain the preceding prefix. -/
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


theorem last_match (h : Hit S 0 0 0) (t₀ : Seed.SameTail S T 0 a)
    (g : Ground S) (f : Ground T) (n : ℕ) :
    Panel (expand T n) (expand T (n+1)) 0 0 ∧
    Seed.SameTail (expand S 0) (expand T (n+1)) 0 (expand T n).values.length := by
  have h' := t₀.cold f.toShape h g.toShape le_rfl
  rw [Nat.zero_add] at h'
  refine ⟨flat_panel h' n,?_⟩
  have b := t₀.next g f (.inl ⟨_,_,le_rfl,h⟩) 0
  have p := block_last h' (n+1)
  have e : (expand T n).values.length = a + (n+1)*(last T-a) := by
    have d := cut_left h'
    rw [h'.width,Nat.succ_mul]
    unfold last at *
    omega
  rw [e]
  refine ⟨b.base,by rw [p.size,b.size,Nat.add_assoc],?_⟩
  intro y l v
  have m := p.sign (y+a) (by omega) (by rw [b.size];omega)
  simpa only [Nat.zero_add,Nat.add_assoc] using
    m.trans (by simpa only [Nat.zero_add] using b.sign y l v)

theorem held_first (p : Panel S T 0 0) (l : S.values.length < T.values.length)
    (d : Ground T) (n : ℕ) : Panel S (expand T n) 0 0 := by
  have k : S.values.length ≤ last T := by unfold last;omega
  refine ⟨p.base,?_,fun x g v =>
    (signature_fixed (frozen T n) (v.trans_le k) 0).symm.trans (p.sign x g v)⟩
  have r := (Nat.zero_le _).trans_lt l
  rcases d.toShape.classify (List.length_pos_iff.mp r) with
    g|⟨_,_,q,_⟩|⟨_,_,_,q⟩|⟨_,_,_,_,q⟩
  · change _ ≤ (expandValues _ _ _).length
    rw [expandValues_of_no_parent _ _ _ g,List.length_take]
    exact le_min k l.le
  · rw [q.width];exact k.trans (Nat.le_add_right _ _)
  · rw [q.hit.width];exact k.trans (Nat.le_add_right _ _)
  · rw [q.width];exact k.trans (Nat.le_add_right _ _)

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
