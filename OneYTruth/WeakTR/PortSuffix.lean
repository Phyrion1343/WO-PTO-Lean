import OneYTruth.WeakTR.PortErase

/-! The reattachment maps Y in order onto exactly the new suffix. -/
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

structure Suffix (D : Class₂ A) (u d e : Obj A) : Prop where
  low : WRel D
  single : Single D
  into : ∀ {i j}, D i j → mem i d ∧ mem j e
  total : ∀ i, mem i d → ∃ j, D i j
  lower : ∀ {i j}, D i j → ¬ mem j u
  cover : ∀ j, mem j e → mem j u ∨ ∃ i, D i j
  lt : ∀ {i j v w}, D i v → D j w → (mem i j ↔ mem v w)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Suffix.injective (p : Suffix D u d e) (o : IsOrd d) (q : D i v) (r : D j v) :
    i = j := by
  rcases SetTree.Build.compare _ _ (member_ord o (p.into q).1) (member_ord o (p.into r).1)
    with m|m|m
  · exact (SetTree.irrefl _ ((p.lt q r).mp m)).elim
  · exact m
  exact (SetTree.irrefl _ ((p.lt r q).mp m)).elim

variable (r₀ : Rehang u a a' b b' g g' e e' h h')
include r₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Rehang.lt (p : Hang g g' i v) (q : Hang g g' j w) : mem i j ↔ mem v w := by
  obtain ⟨k,l,y,t,m,n⟩ := p
  obtain ⟨k',l',z,t',m',n'⟩ := q
  have c := (r₀.large.coordinates n).1.ord r₀.large.count
  have c' := (r₀.large.coordinates n').1.ord r₀.large.count
  rw [r₀.small.lt m m',r₀.large.lt n n']
  constructor
  · rintro (p|⟨rfl,p⟩)
    · exact .inl ((before_mem t' c' _).mpr (by
        have u := (before_mem t c k')
        rcases SetTree.Build.compare _ _ c (member_ord c' t'.1) with q|q|q
        · exact .inl q
        · exact .inr q
        exact (opposite (member_ord c t.1) (u.mp q) p).elim))
    exact .inr ⟨later_same t t' c c',p⟩
  rintro (p|⟨rfl,p⟩)
  · exact .inl (Le.down ((before_mem t' c' _).mp p) (member_ord c' t'.1) t.1)
  exact .inr ⟨before_eq t t',p⟩

theorem Rehang.is_suffix : Suffix (Hang g g') u e' e :=
  ⟨hang_def s g g',fun _ _ _ p q => r₀.single p q,fun p => r₀.into p,
    fun _ m => (r₀.total m).imp fun _ p => p.1,fun p => r₀.suffix s p,
    fun _ p => r₀.boundary s p,fun p q => r₀.lt p q⟩

#print axioms Rehang.is_suffix
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
