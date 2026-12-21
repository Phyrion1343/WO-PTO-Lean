import OneYTruth.WeakTR.PortPacket

/-! All positive positions on a copied carrier point at its actual owner in that copy. A copied t keeps a single real payment and cannot acquire children. -/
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

def Owned (f i y c : Obj A) := ∀ j z, Link f j i z ↔ InPort j c ∧ z = y

def Leaf (K : Class₂ A) (d y : Obj A) := ∀ z, mem z d → ¬K z y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirror.owned (p : Mirror f f' h k i v) (q : Single (Image h k))
    (r : Owned f i y c) (l : Image h k y w) : Owned f' v w c := by
  intro j z
  rw [p]
  constructor
  · rintro ⟨_,g,s⟩
    obtain ⟨u,rfl⟩ := (r _ _).mp g
    exact ⟨u,q s l⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,(r _ _).mpr ⟨u,rfl⟩,l⟩

variable (r₀ : AddressMap x u a b g e h)
include r₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem copied_leaf (l : lookup g (pair k i) v) (p : Leaf K d i)
    (o : IsOrd d) (m : mem u d) : Leaf (Bottom K g x u) e v := by
  rintro y _ ⟨_,_,c,⟨_,_,q,w⟩|⟨_,_,_,_,q,w⟩⟩
  · obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order l w)
    exact p _ (o.1 _ m _ (r₀.coordinates c).2.1) q
  obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order l w)
  exact p _ m q

variable (p₀' : Input f d x u j a t) (z₀ : Exact (ValueAt f g h t x u) e f')
    (b₀' : Preorder K d) (l₀' : Ancestral K f)
include p₀' z₀ b₀' l₀'

theorem Input.packet (n : Le x i) (m : mem i u) (p : ChipPath K x i y)
    (l : lookup g (pair k i) v) (q : Owned f i y c) :
    ∃ w, lookup g (pair k y) w ∧ Owned f' v w c := by
  have e := p₀'.pay
  obtain ⟨r,w⟩ := packet_block s b₀' r₀ (p₀'.prior _ _ _ e).1 (l₀' _ _ _ e) n m p
  have z := (p₀'.actual s r₀ z₀).repeated s
  have k₀ := (r₀.coordinates l).1
  obtain ⟨_,v',_⟩ := r₀.total k₀ w (.inr r)
  exact ⟨_,v',(z.same _ k₀ _ _ m p.1 (r₀.real l n)).owned
    (r₀.single k) q (r₀.real v' r)⟩

theorem Input.exit (n : Le x i) (m : mem i u) (p : ChipPath K x i y)
    (l : lookup g (pair k i) v) (q : Owned f i y (tag₁ A)) (w : Leaf K d i) :
    Leaf (Bottom K g x u) e v ∧ ∃ z, lookup g (pair k y) z ∧ Owned f' v z (tag₁ A) :=
  ⟨copied_leaf r₀ l w b₀'.ord (p₀'.prior _ _ _ p₀'.pay).1,
    p₀'.packet s r₀ z₀ b₀' l₀' n m p l q⟩

#print axioms Input.exit
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
