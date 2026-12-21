import OneYTruth.WeakTR.PortAncestors

/-! The short bottom paths for real chips and t cannot cross an ordinary cut without carrying their owner. Intermediate points are chips, never an ordinary pivot. -/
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

def ChipPath (K : Class₂ A) (x i y : Obj A) :=
  i ≠ x ∧ (K i y ∨
    (∃ f, K i f ∧ f ≠ x ∧ K f y) ∨
    (∃ g f, K i g ∧ g ≠ x ∧ K g f ∧ f ≠ x ∧ K f y))


variable (b₀' : Preorder K d) (r₀ : AddressMap x u a b g e h)
    (u₀' : mem u d) (q₀' : Trace K u x)
include b₀' r₀ u₀' q₀'

theorem parent_in_block (n : Le x i) (m : mem i u) (l : i ≠ x) (q : K i j) :
    Le x j ∧ mem j u := by
  obtain ⟨_,v,t⟩ := b₀'.over s u₀' q₀' (.inl m) (n.resolve_right (Ne.symm l))
  obtain rfl := b₀'.single q v
  exact ⟨t,r₀.ord.1 _ m _ (b₀'.back (b₀'.ord.1 _ u₀' _ m) q)⟩

theorem packet_block (n : Le x i) (m : mem i u) (p : ChipPath K x i y) :
    Le x y ∧ mem y u := by
  rcases p with ⟨l,q|⟨_,q,e,r⟩|⟨_,_,q,e,r,g,t⟩⟩
  · exact parent_in_block s b₀' r₀ u₀' q₀' n m l q
  · obtain ⟨v,w⟩ := parent_in_block s b₀' r₀ u₀' q₀' n m l q
    exact parent_in_block s b₀' r₀ u₀' q₀' v w e r
  obtain ⟨v,w⟩ := parent_in_block s b₀' r₀ u₀' q₀' n m l q
  obtain ⟨v',w'⟩ := parent_in_block s b₀' r₀ u₀' q₀' v w e r
  exact parent_in_block s b₀' r₀ u₀' q₀' v' w' g t

theorem packet_edge (n : Le x i) (m : mem i u) (l : i ≠ x)
    (p : K i j) (v₀ : lookup g (pair k i) v) :
    ∃ w, lookup g (pair k j) w ∧ Bottom K g x u v w := by
  obtain ⟨v',w'⟩ := parent_in_block s b₀' r₀ u₀' q₀' n m l p
  obtain ⟨w,r,_⟩ := r₀.total (r₀.coordinates v₀).1 w' (.inr v')
  exact ⟨w,r,_,_,v₀,.inl ⟨.inr l,_,p,r⟩⟩

theorem packet_exit (n : Le x i) (m : mem i u) (l : i ≠ x)
    (q : K i y) (y₀ : y ≠ x) (r : K y z) (z₀ : z ≠ x) (t : K z w)
    (v₀ : lookup g (pair k i) v) :
    ∃ y' z' w', lookup g (pair k y) y' ∧ lookup g (pair k z) z' ∧ lookup g (pair k w) w' ∧
      Bottom K g x u v y' ∧ Bottom K g x u y' z' ∧ Bottom K g x u z' w' := by
  obtain ⟨_,a,p⟩ := packet_edge s b₀' r₀ u₀' q₀' n m l q v₀
  obtain ⟨l',m'⟩ := parent_in_block s b₀' r₀ u₀' q₀' n m l q
  obtain ⟨_,b',p'⟩ := packet_edge s b₀' r₀ u₀' q₀' l' m' y₀ r a
  obtain ⟨l'',m''⟩ := parent_in_block s b₀' r₀ u₀' q₀' l' m' y₀ r
  obtain ⟨_,c',p''⟩ := packet_edge s b₀' r₀ u₀' q₀' l'' m'' z₀ t b'
  exact ⟨_,_,_,a,b',c',p,p',p''⟩

#print axioms packet_exit
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
