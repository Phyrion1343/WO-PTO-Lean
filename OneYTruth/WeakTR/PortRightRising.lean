import OneYTruth.WeakTR.PortRightHotJoin

/-! Numerical height data at the heated owner and its images, in internal coordinates. -/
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

structure Rising (M : ℕ) (ι ι' : N) (r x u c : Obj A) : Prop where
  mv : Motion ht₀ M ι ι' (tag₁ A) (zero A) x u c
  stats : Stats ht₀ A M ι x r (tag₁ A)
  pos : mem (zero A) r

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (heat : Rising ht₀ M ι₀ ι₁ r x u c)
include heat

omit s [Nonempty R] [Nonempty O] in
theorem Rising.fin : mem r (omega A) := by
  obtain ⟨_,_,rfl,_⟩ := heat.stats
  exact full _ _

theorem Rising.values (p : CopyTo ht₀ M ι₀ k i v) (l : Le k c) (n : mem i u)
    (t : Stats ht₀ A M ι₀ i a b) :
    (OnPath M ι₀ r x i → ∀ w, Plus a k w → Stats ht₀ A M ι₁ v w b) ∧
    (¬OnPath M ι₀ r x i → Stats ht₀ A M ι₁ v a b) := by
  obtain ⟨⟨st,z,⟨o,o',x',a,a',rfl,pay⟩,rfl⟩,⟨_,e,rfl,_⟩,pos⟩ := heat
  obtain rfl := (SetTree.injective A e).symm
  obtain rfl : o = A.raw.S A.raw.zero := SetTree.injective A a
  obtain rfl : o' = A.raw.zero := SetTree.injective A a'
  obtain ⟨u',rfl⟩ := (numbers A _).mp ((omega_ord A).1 _ (full _ _) _ z.1)
  have paid : Script.Internal.Pays A M ι₀ (atNum A 1) A.raw.zero x' := by
    rw [digit_eq]; exact pay
  obtain ⟨_,_,rfl,rfl,rfl⟩ := p
  obtain ⟨_,h,rfl,rfl⟩ := t
  obtain rfl := SetTree.injective A h
  obtain ⟨e₀,g,j⟩ := hot_values ht₀ A _ _ _ _ _ _ _ _ st (succ_eq z) paid rfl
    ((SetTree.lt_num _ _ _).mp pos) ((le_num _ _ _).mp l) ((SetTree.lt_num _ _ _).mp n)
  rw [path_num]
  exact ⟨fun a w b => ⟨_,rfl,(congrArg (num A) (g a)).trans (plusNum s ht₀ _ _ _ b),
    congrArg (num A) e₀⟩,fun t => ⟨_,rfl,congrArg (num A) (j t),congrArg (num A) e₀⟩⟩

#print axioms Rising.values

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
