import OneYTruth.WeakTR.PortSeparateDivide

/-! Restriction and splicing commute with renaming. No word is repartitioned after the seam is filled. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.restrict (h : Transport Eq D f g) (p : Restrict f d e w)
    (q : Restrict g d e z) : Transport Eq D w z := by
  intro x
  rw [q]
  constructor
  · rintro ⟨_,l,_,_,_,_,_,rfl,rfl,m⟩
    obtain ⟨_,_,_,a,rfl,rfl,t⟩ := h.spec.mp l
    exact ⟨_,(p _).mpr ⟨_,a,_,_,_,_,_,rfl,rfl,m⟩,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
  rintro ⟨_,l,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
  obtain ⟨_,a,_,_,_,_,_,rfl,b,m⟩ := (p _).mp l
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj b
  exact ⟨_,h.spec.mpr ⟨_,_,_,a,rfl,rfl,t⟩,_,_,_,_,_,rfl,rfl,m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.splice (a : Transport Eq D f f') (b : Transport Eq D g g')
    (p : Splice f g m e w) (q : Splice f' g' m e z) : Transport Eq D w z := by
  obtain ⟨_,_,x,y,k⟩ := p
  obtain ⟨_,_,x',y',k'⟩ := q
  exact Transport.join (Transport.restrict a x x') (Transport.restrict b y y') k k'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.change (h : Transport Eq D f g)
    (p : ∀ a b i j, mem (triple a b (Addr i)) f → (D i j ↔ K i j)) :
    Transport Eq K f g := by
  intro x
  rw [h]
  constructor
  · rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
    refine ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
    rcases t with ⟨_,_,rfl,rfl,q⟩|r
    · exact .inl ⟨_,_,rfl,rfl,(p _ _ _ _ m).mp q⟩
    exact .inr r
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
  refine ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
  rcases t with ⟨_,_,rfl,rfl,q⟩|r
  · exact .inl ⟨_,_,rfl,rfl,(p _ _ _ _ m).mpr q⟩
  exact .inr r

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win
variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Columns D d f l₀ d' f' l₁)
include src raw col

omit raw in
omit [Nonempty R] in
theorem Twin.old_word (n : Le u d) (m : Le i u)
    (b : D i j) (p : lookup f i w) (q : lookup f' j z) :
    Transport Eq (Twin D g g') w z := by
  refine Transport.change (col.word b p q) ?_
  intro a c y v l
  obtain ⟨_,_,t⟩ := src.words.2 _ _ p
  have k : Link f c i y := ⟨_,p,_,_,l,(t.limits l).2.1,.inr rfl⟩
  have r := m.down (n.ord src.tree.ord) (src.prior _ _ _ k).2
  refine ⟨fun h => Twin.initial s sm lg win h r,?_⟩
  intro b
  obtain ⟨_,p⟩ := win.all y r
  exact Twin.single sm lg win (Twin.initial s sm lg win p r) b ▸ p

#print axioms Transport.splice
#print axioms Twin.old_word

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
