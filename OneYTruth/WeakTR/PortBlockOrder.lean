import OneYTruth.WeakTR.PortPreorder

/-! Reading consecutive copies in preorder. Between two positions of one copy there are only positions of the same copy. The last-to-first gap contains no intervening copy. -/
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

variable (r₀ : AddressMap x u a d g e h)
include r₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.between (l : lookup g (pair k i) v) (r : lookup g (pair k j) w)
    (m : mem v y) (n : mem y w) : ∃ z, lookup g (pair k z) y ∧ mem i z ∧ mem z j := by
  obtain ⟨_,t⟩ := (r₀.pos.onto _).mp ((r₀.pos.ordinal r₀.order).1 _
    ((r₀.pos.onto _).mpr ⟨_,r⟩) _ n)
  obtain ⟨_,_,rfl,_,_,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain t)
  rcases (r₀.lt l t).mp m with p|⟨rfl,p⟩ <;> rcases (r₀.lt t r).mp n with q|⟨q,j₀⟩
  · exact (opposite (Le.ord (r₀.coordinates t).1 r₀.count) (.inl p) q).elim
  · exact (SetTree.irrefl _ (q ▸ p)).elim
  · exact (SetTree.irrefl _ q).elim
  exact ⟨_,t,p,j₀⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.previous (l : lookup g (pair k i) v) (r : lookup g (pair k' x) w)
    (s₀ : Register.Later k k') (m : mem v y) (n : mem y w) :
    ∃ z, lookup g (pair k z) y ∧ mem i z := by
  obtain ⟨_,t⟩ := (r₀.pos.onto _).mp ((r₀.pos.ordinal r₀.order).1 _
    ((r₀.pos.onto _).mpr ⟨_,r⟩) _ n)
  obtain ⟨l₀,z,rfl,b,_,c⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain t)
  have o := (r₀.coordinates r).1.ord r₀.count
  have le : Le l₀ k := by
    rcases (r₀.lt t r).mp n with q|⟨q,j₀⟩
    · exact s₀.2 _ q
    subst l₀
    rcases c with z|c
    · exact (SetTree.zero _ _ (z ▸ s₀.1)).elim
    exact (opposite (member_ord r₀.ord r₀.first) (.inl j₀)
      (c.elim id (fun e => (SetTree.irrefl _ (e ▸ j₀)).elim))).elim
  rcases (r₀.lt l t).mp m with p|⟨rfl,p⟩
  · exact (opposite (member_ord o s₀.1) le p).elim
  exact ⟨_,t,p⟩

omit [Nonempty R] in
theorem AddressMap.bound (p : Image h k i v) : mem v e := by
  obtain ⟨_,m,⟨_,rfl⟩|⟨_,t⟩⟩ := (r₀.eq _ _ _).mp p
  · exact (r₀.pos.onto _).mpr ⟨_,r₀.initial s m⟩
  exact (r₀.pos.onto _).mpr ⟨_,t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.from_tile (p : lookup g (pair k i) v) (n : mem (zero A) k) :
    Le x i :=
  (r₀.coordinates p).2.2.resolve_left (fun eq => SetTree.irrefl _ (eq ▸ n))

#print axioms AddressMap.previous
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
