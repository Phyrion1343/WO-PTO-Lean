import OneYTruth.WeakTR.PortFirstIssue

/-! With no seams the result is exactly the restriction before the payer. -/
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

variable (r₀ : AddressMap x u (zero A) b g e h)
include r₀

omit [Nonempty R] in
theorem original (p : lookup g (pair k i) v) : k = zero A ∧ v = i := by
  obtain ⟨n,l,_⟩ := r₀.coordinates p
  obtain rfl := n.resolve_left (SetTree.zero _ _)
  exact ⟨rfl,r₀.pos.domain.single p (r₀.initial s l)⟩

omit [Nonempty R] in
theorem zero_size : e = u := by
  apply SetTree.ext
  intro v
  refine (r₀.pos.onto v).trans ?_
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨_,_,rfl,_,m,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain p)
    rw [(original s r₀ p).2]
    exact m
  exact fun m => ⟨_,r₀.initial s m⟩

omit [Nonempty R] in
theorem zero_bottom (o : Preorder K d) (q : mem u d) :
    Bottom K g x u v w ↔ mem v u ∧ K v w := by
  constructor
  · rintro ⟨k,i,t,p⟩
    obtain ⟨rfl,rfl⟩ := original s r₀ t
    rcases p with ⟨_,_,l,z⟩|⟨_,_,_,l,_⟩
    · exact ⟨(r₀.coordinates t).2.1,(original s r₀ z).2.symm ▸ l⟩
    exact (SetTree.zero _ _ l.1).elim
  rintro ⟨m,l⟩
  have y := r₀.ord.1 _ m _ (o.back (o.ord.1 _ q _ m) l)
  exact ⟨_,_,r₀.initial s m,.inl ⟨.inl rfl,_,l,r₀.initial s y⟩⟩

omit [Nonempty R] in
theorem edges_trim (o : Preorder K d) (q : mem u d) (v : Encodes (Bottom K g x u) p₀) :
    Exact K u p₀ := by
  intro z
  rw [v z]
  simp only [zero_bottom s r₀ o q]

omit [Nonempty R] in
theorem labels_trim (l : Labels t g e t₀) : Exact (lookup t) u t₀ := by
  obtain rfl := zero_size s r₀
  intro z
  rw [show mem z t₀ ↔ _ from l z]
  constructor
  · rintro ⟨_,_,rfl,m,_,_,p,c⟩
    exact ⟨_,_,rfl,m,(original s r₀ p).2.symm ▸ c⟩
  rintro ⟨_,_,rfl,m,c⟩
  exact ⟨_,_,rfl,m,_,_,r₀.initial s m,c⟩

omit [Nonempty R] in
theorem words_trim (l : Builds f g h t x u e f') : Exact (lookup f) u f' := by
  obtain rfl := zero_size s r₀
  intro z
  rw [show mem z f' ↔ _ from l z]
  constructor
  · rintro ⟨_,_,rfl,m,_,_,p,c⟩
    obtain ⟨rfl,rfl⟩ := original s r₀ p
    rcases c with ⟨_,w⟩|⟨n,_⟩
    · exact ⟨_,_,rfl,m,w⟩
    exact (SetTree.zero _ _ n).elim
  rintro ⟨_,_,rfl,m,c⟩
  exact ⟨_,_,rfl,m,_,_,r₀.initial s m,.inl ⟨rfl,c⟩⟩

#print axioms words_trim
#print axioms edges_trim
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
