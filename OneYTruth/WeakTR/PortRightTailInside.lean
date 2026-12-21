import OneYTruth.WeakTR.PortRightTailMark

/-! Every internal motion of a nonempty gate string spends a strictly smaller history label. -/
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
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (rec₀ : Receipt ht₀ M ι₀ K x a (width ht₀ A M ι₀) m)
include rec₀

theorem Receipt.inside (book : Ledger ht₀ M t K) (st : B.test (stepIndex M) ι₀ ι₁)
    (p : ∀ j, num A j = a → B.test (withinIndex M) ι₀ j) :
    ∃ m', mem m' m ∧ StringAt ht₀ M ι₁ K x a (width ht₀ A M ι₁) m' := by
  obtain ⟨i,b,v,w,rfl,rfl,r,h,y,l,k,u⟩ := rec₀
  have e := SetTree.injective A r
  rw [e] at h
  have z := p _ rfl
  have g := inner_size ht₀ A _ _ _ _ h z
  have v₀ := (panel_bounds ht₀ A M i b).2 (by rw [e];exact g)
  obtain ⟨q,c,f⟩ := replay_inside ht₀ A _ _ _ _ _ (panel_tail ht₀ A _ _ _ _ _ y e)
    st ((SetTree.lt_num _ _ _).mpr v₀) (.inr z)
  obtain ⟨w',m',t',u',l'⟩ := follow_price s book k u c
  obtain ⟨a',b'⟩ := tail_panel ht₀ A _ _ _ _ _ f
  have g' := basin_inside ht₀ A _ _ _ _ _ h st ⟨(SetTree.lt_num _ _ _).mp l,.inr z⟩
  rcases (le_num _ _ _).mpr (basin_bounds ht₀ A _ _ _ _ _ g').2.1 with p'|p'
  · exact ⟨m',l',.inr ⟨q,b,v,w',rfl,rfl,congrArg (num A) b',by rw [b'];exact g',a',p',t',u'⟩⟩
  exact ⟨_,u.le.down u.ord (z_one A),.inl ⟨rfl,p'⟩⟩

#print axioms Receipt.inside

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
