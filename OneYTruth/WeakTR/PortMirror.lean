import OneYTruth.WeakTR.PortReflectMove

/-! Actual roots are attached to the physical host. The old R is the only external real address. -/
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


structure Mirrored (D : Class₂ A) (t b u d p f l e q w z : Obj A) : Prop where
  low : WRel D
  single : Single D
  ends : ∀ {i v}, D i v → mem i d ∧ mem v e
  all : ∀ i, mem i d → ∃ v, D i v
  lt : ∀ {i j v z}, D i v → D j z → (mem i j ↔ mem v z)
  parent : ∀ {i v z}, D i v → (lookup q v z ↔
    (RootAt p i ∧ z = u) ∨ ∃ j, lookup p i j ∧ D j z)
  label : ∀ {i v y}, D i v → lookup l i y → lookup z v y
  off : OffRoot D
  word : ∀ {i v x y}, D i v → lookup f i x → lookup w v y →
    ∃ c, Word (zero A) c x ∧ Word (zero A) c y ∧ Reflects D t b x y

variable (src : Tables d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (p₅ : Mirrored D t b u d p₀ f l₀ e p₁ f' l₁)
include p₅

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.up (m : D i v) (n : D j w) (l : lookup p₀ i j) : lookup p₁ v w :=
  (p₅.parent m).mpr (.inr ⟨_,l,n⟩)

include src
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.inj (t : D i v) (r : D j v) : i = j := by
  rcases SetTree.Build.compare _ _ (member_ord src.tree.ord (p₅.ends t).1)
    (member_ord src.tree.ord (p₅.ends r).1) with h|h|h
  · exact (SetTree.irrefl _ ((p₅.lt t r).mp h)).elim
  · exact h
  exact (SetTree.irrefl _ ((p₅.lt r t).mp h)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.back (r : D i v) (l : Link f' j v z) (ne : z ≠ zero A) :
    ∃ k, Link f j i k ∧ D k z := by
  obtain ⟨_,m⟩ := (src.full.2 _ (p₅.ends r).1).exists
  obtain ⟨_,n,h⟩ := l
  obtain ⟨_,q,y,o⟩ := p₅.word r m n
  obtain ⟨_,a,b⟩ := Reflects.receive o q y h ne
  exact ⟨_,⟨_,m,a⟩,b⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.size (r : D i v) (h : SizeAt f' v c) : SizeAt f i c := by
  obtain ⟨_,m⟩ := (src.full.2 _ (p₅.ends r).1).exists
  obtain ⟨_,n,z⟩ := h
  obtain ⟨_,q,y,_⟩ := p₅.word r m n
  obtain rfl := word_length z y
  exact ⟨_,m,q⟩

include raw
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.kind (r : D i v) (h : Kind l₁ v k) : Kind l₀ i k := by
  obtain ⟨_,q⟩ := (src.data.2 _ (p₅.ends r).1).exists
  obtain ⟨_,n⟩ := h
  exact ⟨_,(raw.data.single (p₅.label r q) n) ▸ q⟩

omit src in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.send (r : D i v) (l : Link f j i x) (a : D x y) : Link f' j v y := by
  obtain ⟨_,n⟩ := raw.word (p₅.ends r).2
  obtain ⟨_,m,k⟩ := l
  obtain ⟨_,_,_,o⟩ := p₅.word r m n
  obtain ⟨_,c,d⟩ := Reflects.send o k
  exact ⟨_,n,p₅.single c a ▸ d⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.sent (l : Link f j i x) : ∃ v w, D i v ∧ D x w ∧ Link f' j v w := by
  obtain ⟨_,m,k⟩ := l
  obtain ⟨_,r⟩ := p₅.all _ (src.full.domain m)
  obtain ⟨_,n⟩ := raw.word (p₅.ends r).2
  obtain ⟨_,_,_,o⟩ := p₅.word r m n
  obtain ⟨_,c,d⟩ := Reflects.send o k
  exact ⟨_,_,r,c,_,n,d⟩

#print axioms Mirrored.sent

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
