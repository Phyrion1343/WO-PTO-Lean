import OneYTruth.WeakTR.PortCopyWindow

/-! Compose the real addresses in the private forest with the address map for one row. -/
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


def Through (E : Class₂ A) (h k i w : Obj A) :=
  ∃ z, E i z ∧ Image h k z w

theorem through_low {E : Class₂ A} (t : WRel E) (h k : Obj A) : WRel (Through E h k) := by
  intro X Γ i w a b
  refine exObj s ?_
  intro Y Δ π m z c
  exact (t (a.comp (m.ground B)) c).and (Defined.arithmetic s
    ((Expr.const _ h).entry ((Expr.const _ k).pair c) (b.comp (m.ground B))))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.through {E : Class₂ A}
    (p : Transport Eq E y z) (q : Transport Eq (Image h k) z w) :
    Transport Eq (Through E h k) y w := by
  intro t
  constructor
  · intro m
    obtain ⟨_,n,_,_,_,_,_,_,rfl,rfl,rfl,rfl,r⟩ := (q _).mp m
    obtain ⟨_,_,_,u,rfl,rfl,c⟩ := p.spec.mp n
    refine ⟨_,u,_,_,_,_,_,_,rfl,rfl,rfl,rfl,?_⟩
    rcases c with ⟨_,_,rfl,rfl,b⟩|⟨n,rfl⟩
    · obtain ⟨_,a,rfl⟩ := r.real
      exact .inl ⟨_,_,rfl,rfl,_,b,a⟩
    exact .inr ⟨n,r.off n⟩
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,r⟩
  rcases r with ⟨_,_,rfl,rfl,_,b,c⟩|⟨n,rfl⟩
  · exact q.spec.mpr ⟨_,_,_,p.spec.mpr ⟨_,_,_,m,rfl,rfl,.inl ⟨_,_,rfl,rfl,b⟩⟩,
      rfl,rfl,.inl ⟨_,_,rfl,rfl,c⟩⟩
  exact q.spec.mpr ⟨_,_,_,p.spec.mpr ⟨_,_,_,m,rfl,rfl,.inr ⟨n,rfl⟩⟩,
    rfl,rfl,.inr ⟨n,rfl⟩⟩

variable {E : Class₂ A}
variable (lg : AddressMap x' u' a b' g' e' h')
include lg

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Through.single (n : Single E) (k : Obj A) :
    Single (Through E h' k) := by
  rintro i v w ⟨_,b,c⟩ ⟨_,p,q⟩
  obtain rfl := n b p
  exact lg.single _ c q

omit [Nonempty R] in
theorem AddressMap.tile (p : Image h' k i w) (q : k = zero A ∨ Le x' i) :
    lookup g' (pair k i) w := by
  obtain ⟨l,n,_⟩ := (lg.eq _ _ _).mp p
  obtain ⟨_,r,_⟩ := lg.total l n q
  exact (lg.single _ (lg.origin s r) p) ▸ r

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AddressMap.row_lt
    (p : lookup g' (pair k i) v) (q : lookup g' (pair k j) w) :
    mem v w ↔ mem i j := by
  rw [lg.lt p q]
  exact ⟨fun t => (t.resolve_left (SetTree.irrefl _)).2,
    fun t => .inr ⟨rfl,t⟩⟩

#print axioms Transport.through
#print axioms AddressMap.tile

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
