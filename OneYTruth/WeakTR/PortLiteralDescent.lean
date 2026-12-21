import OneYTruth.WeakTR.PortLiteralAllowed

/-! Literal-one decomposition, expressed by minimal bad successors. A positive split has the shorter-count child as safe prefix. -/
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

open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

theorem Stranded.descend {a : N} (bad : Stranded ht₀ A M ι₀)
    (pos : B.test lessIndex A.raw.zero ((widthNo ht₀ M).app ι₀))
    (act : B.test (withinIndex M) ι₀ a ∨ Script.Internal.Pays A M ι₀ A.raw.zero A.raw.zero A.raw.zero) :
    ∃ v, B.test (stepIndex M) ι₀ v ∧
      ((countNo ht₀ M).app v = A.raw.zero ∨ B.test (withinIndex M) ι₀ a) ∧
      Stranded ht₀ A M v := by
  obtain ⟨p,j,safe,b,pre,tail⟩ := bad
  obtain ⟨q,h⟩ := minimal_child s ht₀ b
  have st := (history_eq A M _ _).mp h.1.1
  by_cases u : (countNo ht₀ M).app q = A.raw.zero ∨ B.test (withinIndex M) ι₀ a
  · obtain ⟨t,v,c,e,w⟩ := last_inside ht₀ A M _ _ _ _ pre tail st
      (allow_origin ht₀ A M _ _ pos act)
    exact ⟨v,c,by rw [e];exact u,p,q,safe,h.1.2,t,w⟩
  obtain ⟨z,d⟩ := not_or.mp u
  obtain ⟨k,l⟩ := (A.pred _).resolve_left z
  obtain ⟨r,g,f⟩ := choose_count ht₀ M _ _ k st
  have e : (countNo ht₀ M).app q = A.raw.S ((countNo ht₀ M).app r) := by rw [f,l]
  have r₀ : ¬ Bad (HistoryMove A M) (num A r) := by
    intro w
    apply h.2 r ⟨(history_eq A M _ _).mpr g,w⟩
    rw [e]
    exact (SetTree.lt_num _ _ _).mp ((SetTree.successor _ _ _).mpr (.inr rfl))
  obtain ⟨t,v,c,y,w⟩ := last_outside ht₀ A M _ _ _ _ _ tail st g e pos (act.resolve_left d)
  exact ⟨v,c,.inl y,r,q,r₀,h.1.2,t,w⟩

theorem Stranded.not_one (bad : Stranded ht₀ A M ι₀)
    (l : (widthNo ht₀ M).app ι₀ = digit A 1)
    (u : (heightNo ht₀ M).eval A ι₀ A.raw.zero = A.raw.zero) : False := by
  obtain ⟨p,j,safe,b,pre,tail⟩ := bad
  obtain ⟨q,h⟩ := minimal_child s ht₀ b
  have st := (history_eq A M _ _).mp h.1.1
  exact safe (same_bad s ht₀ M (lone_end ht₀ A M _ _ _ _ tail pre l u st) h.1.2)

#print axioms Stranded.descend


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
