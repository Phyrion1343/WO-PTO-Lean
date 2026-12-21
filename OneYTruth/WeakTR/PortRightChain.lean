import OneYTruth.WeakTR.PortRightRise

/-! Express the reflexive ancestor test on internal coordinates. -/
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
def OnPath (m : ℕ) (ι : N) (r x y : Obj A) :=
  ∃ a i j, num A a = r ∧ num A i = x ∧ num A j = y ∧ (j = i ∨ Ascends A m ι a i j)

theorem path_low (m : ℕ) (ι : N) (r₀ : Shown B Γ p) (x₀ : Shown B Γ q) (y₀ : Shown B Γ l) :
    Defined B Γ (fun z => OnPath m ι (p z) (q z) (l z)) := by
  refine Defined.exN ?_
  intro Y Δ π h a u
  refine Defined.exN ?_
  intro Z Θ ρ k i v
  refine Defined.exN ?_
  intro Y' Δ' τ l j w
  let t := (h.trans (k.trans l)).ground B
  let b := (k.trans l).num u
  refine (Defined.arithmetic s ((Expr.num A b).eq (r₀.comp t))).and
    ((Defined.arithmetic s ((Expr.num A (l.num v)).eq (x₀.comp t))).and
    ((Defined.arithmetic s ((Expr.num A w).eq (y₀.comp t))).and
    ((Defined.eqN s w (l.num v)).or ?_)))
  exact (Known.pair A (plain s (Term.const ι)) (plain s b)).test
    (Known.pair A (plain s (l.num v)) (plain s w)) (ascendIndex m)

section
omit s [Nonempty R] [Nonempty O]

omit [Nonempty N] in
theorem path_num (A : Numbers B) (m : ℕ) (ι r x y : N) :
    OnPath m ι (num A r) (num A x) (num A y) ↔ (y = x ∨ Ascends A m ι r x y) := by
  constructor
  · rintro ⟨_,_,_,a,b,c,t⟩
    obtain rfl := SetTree.injective A a
    obtain rfl := SetTree.injective A b
    obtain rfl := SetTree.injective A c
    exact t
  exact fun t => ⟨_,_,_,rfl,rfl,rfl,t⟩

theorem OnPath.up (p : OnPath M ι₀ r x y) (q : Leg M ι₀ r v y)
    (l : mem v (width ht₀ A M ι₀)) : OnPath M ι₀ r x v := by
  obtain ⟨_,_,_,rfl,rfl,rfl,d⟩ := p
  obtain ⟨_,_,_,a,rfl,b,e⟩ := q
  obtain rfl := SetTree.injective A a
  obtain rfl := SetTree.injective A b
  exact ⟨_,_,_,rfl,rfl,rfl,.inr (ascend_up ht₀ A _ _ _ _ _ _ ((SetTree.lt_num _ _ _).mp l) e d)⟩

theorem OnPath.down (p : OnPath M ι₀ r x y) (l : mem y (width ht₀ A M ι₀)) :
    y = x ∨ ∃ v, Leg M ι₀ r y v ∧ OnPath M ι₀ r x v := by
  obtain ⟨_,_,_,rfl,rfl,rfl,d|d⟩ := p
  · exact .inl (congrArg _ d)
  obtain ⟨_,q,t⟩ := ascend_down ht₀ A _ _ _ _ _ ((SetTree.lt_num _ _ _).mp l) d
  exact .inr ⟨_,⟨_,_,_,rfl,rfl,rfl,q⟩,_,_,_,rfl,rfl,rfl,t⟩
end
#print axioms path_low
#print axioms OnPath.down

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
