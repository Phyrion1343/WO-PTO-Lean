import OneYTruth.WeakTR.PortRightColdSeam

/-! The actual ordinary column and both sources of ordinary parents, in internal coordinates. -/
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
variable (mv₀ : Motion ht₀ M ι₀ ι₁ (zero A) r x u c)
include mv₀

section
omit s [Nonempty R] [Nonempty O]

theorem Motion.ordinary_stats (p : CopyTo ht₀ M ι₀ k i v) (l : Le k c) (n : mem i u)
    (t : Stats ht₀ A M ι₀ i a b) : Stats ht₀ A M ι₁ v a b := by
  obtain ⟨st,z,⟨o,r',x',a,rfl,rfl,pay⟩,rfl⟩ := mv₀
  obtain rfl : o = A.raw.zero := SetTree.injective A a
  obtain ⟨u',rfl⟩ := (numbers A _).mp ((omega_ord A).1 _ (full _ _) _ z.1)
  obtain ⟨_,_,rfl,rfl,rfl⟩ := p
  obtain ⟨_,h,rfl,rfl⟩ := t
  obtain rfl := SetTree.injective A h
  obtain ⟨e,g⟩ := cold_values ht₀ A _ _ _ _ _ _ _ _ st (succ_eq z) pay
    ((le_num _ _ _).mp l) ((SetTree.lt_num _ _ _).mp n)
  exact ⟨_,rfl,congrArg (num A) e,congrArg (num A) g⟩

theorem Motion.ordinary_leg (p : CopyTo ht₀ M ι₀ k i v) (q : CopyTo ht₀ M ι₀ k y w)
    (l : Le k c) (n : mem i u) (side : i ≠ x ∨ Le r a ∨ k = zero A)
    (t : Leg M ι₀ a i y) : Leg M ι₁ a v w := by
  obtain ⟨st,z,⟨o,r',x',a,rfl,rfl,pay⟩,rfl⟩ := mv₀
  obtain rfl : o = A.raw.zero := SetTree.injective A a
  obtain ⟨u',rfl⟩ := (numbers A _).mp ((omega_ord A).1 _ (full _ _) _ z.1)
  obtain ⟨_,_,rfl,rfl,rfl⟩ := p
  obtain ⟨_,_,g,rfl,rfl⟩ := q
  obtain rfl := SetTree.injective A g
  obtain ⟨_,_,_,rfl,h,b,t⟩ := t
  obtain rfl := SetTree.injective A h
  obtain rfl := SetTree.injective A b
  apply (leg_num _ _ _ _ _ _).mpr
  refine cold_parent ht₀ A _ _ _ _ _ _ _ _ st (succ_eq z) pay
    ((le_num _ _ _).mp l) ((SetTree.lt_num _ _ _).mp n) _ _ ?_ t
  exact side.imp (fun j k => j (congrArg (num A) k))
    (Or.imp ((le_num _ _ _).mp) (fun b => SetTree.injective A b))

theorem Motion.ordinary_seam (p : CopyTo ht₀ M ι₀ k x v) (q : CopyTo ht₀ M ι₀ k' y w)
    (l : Le k c) (n : Register.Later k' k) (r₀ : mem a r)
    (t : Leg M ι₀ a u y) : Leg M ι₁ a v w := by
  obtain ⟨st,z,⟨o,r',x',a,rfl,rfl,pay⟩,rfl⟩ := mv₀
  obtain rfl : o = A.raw.zero := SetTree.injective A a
  obtain ⟨u',rfl⟩ := (numbers A _).mp ((omega_ord A).1 _ (full _ _) _ z.1)
  obtain ⟨_,_,rfl,g,rfl⟩ := p
  obtain rfl := SetTree.injective A g
  obtain ⟨_,_,rfl,rfl,rfl⟩ := q
  obtain rfl := succ_eq n
  obtain ⟨_,_,_,rfl,h,b,t⟩ := t
  obtain rfl := SetTree.injective A h
  obtain rfl := SetTree.injective A b
  exact (leg_num _ _ _ _ _ _).mpr (cold_prev ht₀ A _ _ _ _ _ _ _ st (succ_eq z) pay
    ((le_num _ _ _).mp l) _ _ ((SetTree.lt_num _ _ _).mp r₀) t)
end

#print axioms Motion.ordinary_leg
#print axioms Motion.ordinary_seam

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
