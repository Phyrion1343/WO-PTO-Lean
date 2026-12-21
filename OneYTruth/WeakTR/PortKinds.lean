import OneYTruth.WeakTR.PortSeven

/-! Point kinds, marks, lengths and admissible positive targets of §1.2. -/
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

noncomputable def normal (A : Numbers B) := pair (tag₀ A) (tag₀ A)
noncomputable def solid (A : Numbers B) := pair (tag₀ A) (tag₁ A)
noncomputable def chipF (A : Numbers B) := pair (tag₁ A) (tag₀ A)
noncomputable def chipG (A : Numbers B) := pair (tag₁ A) (tag₁ A)
noncomputable def exitT (A : Numbers B) := pair (tag₂ A) (tag₀ A)

def Kind (l i k : Obj A) := ∃ m, lookup l i (pair k m)
def MarkAt (l i m : Obj A) := ∃ k, lookup l i (pair k m)
def SizeAt (f i c : Obj A) := ∃ w, lookup f i w ∧ Word (zero A) c w
def HeightAt (f i c : Obj A) := IsOrd c ∧ ∃ r, SizeAt f i r ∧ Register.Later r c
def Ordinary (l i : Obj A) := Kind l i (normal A) ∨ Kind l i (solid A)
def Chip (l i : Obj A) := Kind l i (chipF A) ∨ Kind l i (chipG A)
def Capacity (f l i c : Obj A) :=
  (Kind l i (normal A) ∧ HeightAt f i c) ∨ (Kind l i (solid A) ∧ SizeAt f i c)
def Within (f l : Obj A) := ∀ x y j, Link f j x y → ∃ c, Capacity f l y c ∧ Le j c

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Kind.unique (p : Single (lookup l₀)) (q : Kind l₀ i x) (r : Kind l₀ i y) : x = y := by
  obtain ⟨_,m⟩ := q
  obtain ⟨_,n⟩ := r
  exact (pair_split (p m n)).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MarkAt.unique (p : Single (lookup l₀)) (q : MarkAt l₀ i x) (r : MarkAt l₀ i y) : x = y := by
  obtain ⟨_,m⟩ := q
  obtain ⟨_,n⟩ := r
  exact (pair_split (p m n)).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SizeAt.unique (p : HasWords f d) (q : SizeAt f i x) (r : SizeAt f i y) : x = y := by
  obtain ⟨_,m,t⟩ := q
  obtain ⟨_,n,h⟩ := r
  obtain rfl := p.1 _ _ _ m n
  exact word_length t h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem HeightAt.unique (p : HasWords f d) (q : HeightAt f i x) (r : HeightAt f i y) : x = y := by
  obtain ⟨a,_,m,t⟩ := q
  obtain ⟨b,_,n,h⟩ := r
  obtain rfl := m.unique p n
  exact later_same t h a b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Capacity.ordinary (q : Capacity f l₀ i c) : Ordinary l₀ i :=
  q.imp And.left And.left

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Capacity.unique (p : Single (lookup l₀)) (w : HasWords f d)
    (q : Capacity f l₀ i x) (r : Capacity f l₀ i y) : x = y := by
  rcases q with ⟨a,u⟩|⟨a,u⟩ <;> rcases r with ⟨b,v⟩|⟨b,v⟩
  · exact u.unique w v
  · exact (tag₀₁ A (pair_split (a.unique p b)).2).elim
  · exact (tag₀₁ A (pair_split (b.unique p a)).2).elim
  exact u.unique w v

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Capacity.fits (h : Capacity f l₀ i c) (p : HasWords f d) (l : Le j c)
    (m : mem y j) (w : SizeAt f i r) : Le y r := by
  rcases h with ⟨_,o,_,q,t⟩|⟨_,q⟩
  · obtain rfl := q.unique p w
    exact t.2 _ (l.down o m)
  obtain rfl := q.unique p w
  obtain ⟨_,_,v⟩ := q
  exact .inl (l.down v.finish m)

#print axioms Capacity.fits
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
