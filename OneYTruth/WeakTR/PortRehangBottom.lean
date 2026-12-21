import OneYTruth.WeakTR.PortRehangFirst

/-! All other bottom edges of the saved Y are carried by the same reattachment map as their positive addresses. -/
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
variable (p₀' : Rehang u a a' b b' g g' e e' h h')
include p₀'

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.origin (l : Hang g g' y z) (p : lookup g' (pair k i) y) :
    ∃ k', Register.Later k k' ∧ lookup g (pair k' i) z := by
  obtain ⟨_,_,_,q,r,t⟩ := l
  obtain ⟨rfl,rfl⟩ := pair_split (p₀'.small.pos.injective p₀'.small.order p r)
  exact ⟨_,q,t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.into (l : Hang g g' y z) : mem y e' ∧ mem z e := by
  obtain ⟨_,_,_,_,q,r⟩ := l
  exact ⟨(p₀'.small.pos.onto _).mpr ⟨_,q⟩,(p₀'.large.pos.onto _).mpr ⟨_,r⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.bottom (l : Hang g g' y z)
    (p : Bottom K g' (zero A) u y v) (n : ∀ j, ¬ K (zero A) j) :
    ∃ w, Hang g g' v w ∧ Bottom K g (zero A) u z w := by
  obtain ⟨k,i,q,n₀⟩ := p
  obtain ⟨k',m,r⟩ := p₀'.origin l q
  have t := (p₀'.large.coordinates r).1
  rcases n₀ with ⟨_,j,k₀,y₀⟩|⟨rfl,b,j,v₀,k₀,y₀⟩
  · have h := (p₀'.small.coordinates y₀).2.1
    obtain ⟨_,a,_⟩ := p₀'.large.total t h
      (.inr (at_zero (member_ord p₀'.large.ord h)).symm)
    have i₀ : i ≠ zero A := fun eq => n _ (eq ▸ k₀)
    exact ⟨_,⟨_,_,_,m,y₀,a⟩,_,_,r,.inl ⟨.inr i₀,_,k₀,a⟩⟩
  have h := (p₀'.small.coordinates y₀).2.1
  obtain ⟨_,a,_⟩ := p₀'.large.total (.inl (t.down p₀'.large.count m.1)) h
    (.inr (at_zero (member_ord p₀'.large.ord h)).symm)
  exact ⟨_,⟨_,_,_,v₀,y₀,a⟩,_,_,r,.inr ⟨rfl,_,_,m,k₀,a⟩⟩

omit [Nonempty R] in
theorem Rehang.suffix (l : Hang g g' y z) : ¬mem z u := by
  intro n
  obtain ⟨_,_,_,q,_,m⟩ := l
  obtain ⟨rfl,_⟩ := pair_split (p₀'.large.pos.injective p₀'.large.order m
    (p₀'.large.initial s n))
  exact SetTree.zero _ _ q.1

#print axioms Rehang.bottom
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
