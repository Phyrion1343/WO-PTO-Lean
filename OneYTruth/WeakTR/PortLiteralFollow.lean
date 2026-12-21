import OneYTruth.WeakTR.PortLiteralBridge

/-! All protected successors and all zero successors lift to a genuine work step on the matching suffix. -/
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


theorem inside_forward (u : Seed.SameTail S T a b) (d : Ground S) (f : Ground T)
    (q : Inside S a) : Inside T (a+b) := by
  rcases q with ⟨k,c,l,h⟩|⟨c,l,h⟩
  · exact .inl ⟨_,_,Nat.add_le_add_right l b,u.cold f.toShape h d.toShape l⟩
  exact .inr ⟨_,Nat.add_le_add_right l b,u.heat f.toShape d.toShape h l⟩

theorem delete_together (u : Seed.SameTail S T a b) (d : Ground S) (f : Ground T)
    (l : a < S.values.length) :
    Seed.SameTail (expand S 0) (expand T 0) a b := by
  have g := u.size
  have h := zero_width d (by omega)
  have k := zero_width f (by omega)
  refine ⟨by rw [h]; unfold last;omega,by rw [h,k];unfold last;omega,?_⟩
  intro x t w
  rw [h] at w
  exact u.before t w 0

theorem syncEnd.follow (u : syncEnd m i v k)
    (l : k+1 < Script.width m i) (p : Child m i q)
    (h : Script.digit m q = 0 ∨ withinCut m i k) :
    ∃ z, LegalWork m v z ∧ syncEnd m q z k := by
  have g := u.size
  have d : 4 < Script.width m v := by omega
  obtain ⟨z,s₀,e⟩ := choose_native m v (Script.digit m q)
    (List.length_pos_iff.mp (show 0 < Script.width m v by omega))
  have go : Script.digit m z = 0 ∨ withinCut m v 3 := by
    rw [e,withinCut_iff]
    rcases h with r|r
    · exact .inl r
    right
    have t := withinCut_iff.mp r
    rcases u with ⟨a,y⟩|⟨a,y⟩
    · have m₀ := inside_forward (twins_iff.mp y) (shape m i) (shape m v) t
      rwa [Nat.add_sub_of_le a] at m₀
    exact (twins_iff.mp y).reverse_inside (shape m v) (shape m i) (by rwa [Nat.add_sub_of_le a])
  refine ⟨z,⟨s₀,d,go⟩,?_⟩
  rcases u with ⟨a,y⟩|⟨a,y⟩
  · refine .inl ⟨a,twins_iff.mpr ?_⟩
    rw [(expr_step p).2,(expr_step s₀).2,e]
    rcases h with r|r
    · rw [r];exact delete_together (twins_iff.mp y) (shape m i) (shape m v)
        (show k < Script.width m i by omega)
    exact (twins_iff.mp y).next (shape m i) (shape m v) (withinCut_iff.mp r) _
  refine .inr ⟨a,twins_iff.mpr ?_⟩
  rw [(expr_step p).2,(expr_step s₀).2,← e]
  rcases go with r|r
  · rw [r];exact delete_together (twins_iff.mp y) (shape m v) (shape m i)
      (show 3 < Script.width m v by omega)
  exact (twins_iff.mp y).next (shape m v) (shape m i) (withinCut_iff.mp r) _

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
