import OneYTruth.WeakTR.PortLimits

/-! The real owner of an F or G chip and of a t exit is fixed by bottom edges. -/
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

def ViaF (K : Class₂ A) (l i y : Obj A) := K i y ∧ Kind l y (normal A)
def ViaG (K : Class₂ A) (l i y : Obj A) :=
  ∃ z, K i z ∧ Kind l z (chipF A) ∧ ViaF K l z y
def ViaT (K : Class₂ A) (l i y : Obj A) :=
  ∃ z, K i z ∧ Kind l z (chipG A) ∧ ViaG K l z y

def Belongs (K : Class₂ A) (l i y : Obj A) :=
  (Kind l i (chipF A) ∧ ViaF K l i y) ∨ (Kind l i (chipG A) ∧ ViaG K l i y)

def Packet (K : Class₂ A) (f l i : Obj A) :=
  ∃ y c, Belongs K l i y ∧ HeightAt f y c ∧ SizeAt f i c ∧ Owned f i y c

def Exit (K : Class₂ A) (d f l i : Obj A) :=
  Kind l i (exitT A) ∧ MarkAt l i (zero A) ∧ Leaf K d i ∧ SizeAt f i (tag₁ A) ∧
    ∃ y, ViaT K l i y ∧ Owned f i y (tag₁ A)

def Point (K : Class₂ A) (d f l i : Obj A) :=
  (Kind l i (normal A) ∧ ∃ c, SizeAt f i c ∧ mem (zero A) c) ∨
  (Kind l i (solid A) ∧ ∃ c, SizeAt f i c ∧ mem (tag₁ A) c) ∨
  Packet K f l i ∨ Exit K d f l i

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Ordinary.off_chip (p : Single (lookup l₀)) (q : Ordinary l₀ x) (k : Chip l₀ i) :
    i ≠ x := by
  rintro rfl
  rcases q with q|q <;> rcases k with k|k <;> exact tag₀₁ A (pair_split (q.unique p k)).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Ordinary.off_exit (p : Single (lookup l₀)) (q : Ordinary l₀ x) (k : Kind l₀ i (exitT A)) :
    i ≠ x := by
  rintro rfl
  rcases q with q|q <;> exact tag₀₂ A (pair_split (q.unique p k)).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Belongs.chip (p : Belongs K l₀ i y) : Chip l₀ i := p.imp And.left And.left

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Belongs.owner (p : Belongs K l₀ i y) : Kind l₀ y (normal A) := by
  rcases p with ⟨_,_,w⟩|⟨_,_,_,_,_,w⟩ <;> exact w

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ViaT.owner (p : ViaT K l₀ i y) : Kind l₀ y (normal A) := by
  obtain ⟨_,_,_,_,_,_,_,w⟩ := p
  exact w

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Within.target (r : Within f l₀) (m : Link f j u x) : Ordinary l₀ x := by
  obtain ⟨_,q,_⟩ := r _ _ _ m
  exact q.ordinary

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Point.positive (p : Point K d f l₀ i) : ∃ c, SizeAt f i c ∧ mem (zero A) c := by
  rcases p with ⟨_,p⟩|⟨_,c,w,q⟩|⟨_,c,_,⟨o,_,_,r⟩,w,_⟩|⟨_,_,_,w,_⟩
  · exact p
  · obtain ⟨_,w,h⟩ := w
    exact ⟨_,⟨_,w,h⟩,h.finish.1 _ q _ (z_one A)⟩
  · exact ⟨_,w,Le.up (at_zero (member_ord o r.1)).symm o r.1⟩
  exact ⟨_,w,z_one A⟩

#print axioms Point.positive
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
