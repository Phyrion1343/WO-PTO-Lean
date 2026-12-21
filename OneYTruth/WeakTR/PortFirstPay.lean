import OneYTruth.WeakTR.PortFrameLow

/-! At the first row there is no positive prefix crossing between the copies. -/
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
theorem CutAt.one (p : CutAt f u x (tag₁ A) m) : m = zero A :=
  ((SetTree.successor _ _ _).mp p.1).resolve_left (SetTree.zero _ _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem empty_mapping (p : Earlier f d) (q : lookup f (zero A) w)
    (v : Word (zero A) c w) : Transport Eq D w w := by
  intro y
  have n {a b x} (m : mem (triple a b x) w) (i) : x ≠ Addr i := by
    rintro rfl
    have l : Link f b (zero A) i := ⟨_,q,_,_,m,(v.limits m).2.1,.inr rfl⟩
    exact SetTree.zero _ _ (p _ _ _ l).2
  constructor
  · intro h
    obtain ⟨_,_,_,rfl,_⟩ := v.bounded _ h
    exact ⟨_,h,_,_,_,_,_,_,rfl,rfl,rfl,rfl,.inr ⟨n h,rfl⟩⟩
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,l⟩
  rw [l.off (n m)]
  exact m

structure Independent (p f l u y z : Obj A) : Prop where
  state : ∃ e p' f' l' d q w t, ∃ D : Class₂ A,
    y = Diagram e p' f' l' ∧ z = Diagram d q w t ∧
    Preserved p f l u p' f' l' ∧ Suffix D u d e ∧
    Attached D (lookup p) (lookup p') (lookup q) u ∧
    (∀ i j r, D i j → (lookup t i r ↔ lookup l' j r)) ∧
    ∀ i j r v, D i j → lookup w i r → lookup f' j v → Transport Eq D r v

theorem Installed.first (p : Installed p₀ f l₀ u (zero A) y z)
    (o : Frame d p₀ f l₀) (m : mem u d)
    (a : ∃ d' q w t, z = Diagram d' q w t ∧ Frame d' q w t) :
    Independent p₀ f l₀ u y z := by
  obtain ⟨_,_,_,_,_,_,_,_,D,rfl,rfl,h,v,l,n,r,t⟩ := p.state
  obtain ⟨_,_,_,_,eq,c⟩ := a
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  refine ⟨_,_,_,_,_,_,_,_,D,rfl,rfl,h,v,l,n,?_⟩
  intro i j b w q x y
  by_cases k : i = zero A
  · subst i
    obtain ⟨_,_,b₀⟩ := c.words.2 _ _ x
    obtain ⟨_,f₀⟩ := o.word m
    obtain ⟨_,_,u₀⟩ := o.words.2 _ _ f₀
    obtain rfl := Splice.first s u₀ b₀ (t _ _ _ _ _ q x b₀ f₀ y)
    exact empty_mapping c.prior x b₀
  exact r _ _ _ _ q k x y

#print axioms Installed.first
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
