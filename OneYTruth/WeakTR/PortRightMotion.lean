import OneYTruth.WeakTR.PortRightTile

/-! The two copy maps agree on all tiles, including the retained zeroth copy. -/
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

structure Motion (M : ℕ) (ι ι' : N) (a r x u c : Obj A) : Prop where
  step : B.test (stepIndex M) ι ι'
  fin : Register.Later u (width ht₀ A M ι)
  paid : Payment M ι a r x
  copies : count ht₀ A M ι' = c


variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (mv₀ : Motion ht₀ M ι₀ ι₁ a r x u c)
include mv₀

section
omit s [Nonempty R] [Nonempty O]

theorem Motion.old : mem u (omega A) := (omega_ord A).1 _ (full _ _) _ mv₀.fin.1
theorem Motion.small : mem c (omega A) := by rw [← mv₀.copies];exact full _ _

theorem Motion.target (t : Tile x u c (pair k i)) (p : CopyTo ht₀ M ι₀ k i v) :
    mem v (width ht₀ A M ι₁) := by
  obtain ⟨st,z,⟨_,_,_,rfl,rfl,rfl,pay⟩,rfl⟩ := mv₀
  obtain ⟨_,rfl⟩ := (numbers A _).mp ((omega_ord A).1 _ (full _ _) _ z.1)
  obtain ⟨_,_,rfl,rfl,rfl⟩ := p
  obtain ⟨l,h,q⟩ := (valid_tile _ _ _ _ _ _).mp t
  exact (SetTree.lt_num _ _ _).mpr (count_bound ht₀ A _ _ _ _ _ _ _ _ _ st (succ_eq z) pay l h q)

theorem Motion.preserves (p : Tile x u c (pair k i)) (q : Tile x u c (pair k' i'))
    (h : CopyTo ht₀ M ι₀ k i v) (t : CopyTo ht₀ M ι₀ k' i' w)
    (l : Precedes (pair k i) (pair k' i')) : mem v w := by
  obtain ⟨st,z,⟨_,_,_,rfl,rfl,rfl,pay⟩,rfl⟩ := mv₀
  obtain ⟨_,rfl⟩ := (numbers A _).mp ((omega_ord A).1 _ (full _ _) _ z.1)
  obtain ⟨_,_,rfl,rfl,rfl⟩ := h
  obtain ⟨_,_,rfl,rfl,rfl⟩ := t
  exact (SetTree.lt_num _ _ _).mpr (shift_before ht₀ A _ _ _ _ _ _ _ _ _ _ _
    st (succ_eq z) pay ((valid_tile _ _ _ _ _ _).mp p)
    ((valid_tile _ _ _ _ _ _).mp q) ((num_before _ _ _ _ _).mp l))

theorem Motion.onto (h : mem y (width ht₀ A M ι₁)) :
    ∃ k i, Tile x u c (pair k i) ∧ CopyTo ht₀ M ι₀ k i y := by
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord _).1 _ (full _ _) _ h)
  obtain ⟨st,z,⟨_,_,_,rfl,rfl,rfl,pay⟩,rfl⟩ := mv₀
  obtain ⟨_,rfl⟩ := (numbers A _).mp ((omega_ord A).1 _ (full _ _) _ z.1)
  obtain ⟨_,_,k,rfl⟩ := shift_onto ht₀ A _ _ _ _ _ _ _ _ st (succ_eq z) pay
    ((SetTree.lt_num _ _ _).mp h)
  exact ⟨_,_,(valid_tile _ _ _ _ _ _).mpr k,_,_,rfl,rfl,rfl⟩

theorem Motion.freeze (h : mem y x) (l : Le k c) : CopyTo ht₀ M ι₀ k y y := by
  obtain ⟨_,rfl⟩ := (numbers _ _).mp (Le.up l (omega_ord _) mv₀.small)
  obtain ⟨_,_,_,rfl,rfl,rfl,pay⟩ := mv₀.paid
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord _).1 _ (full _ _) _ h)
  exact ⟨_,_,rfl,rfl,congrArg (num A)
    (shift_fixed ht₀ A _ _ _ _ _ _ _ pay ((SetTree.lt_num _ _ _).mp h))⟩
end
#print axioms Motion.onto

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
