import OneYTruth.WeakTR.PortReflectCuts

/-! Corresponding copies use the same absolute seam. Templates pass precisely their original host interval. -/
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
theorem Reflects.join (l : Reflects D t b f w) (r : Reflects D t b g w)
    (h : Join f g v) : Reflects D t b v w :=
  fun _ _ _ a => ((h _).mp a).elim (l _ _ _) (r _ _ _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.splice (q : Reflects D t b f w) (p : Reflects D t b g z)
    (f₀ : Word (zero A) d f) (w₀ : Word (zero A) d w)
    (g₀ : Word (zero A) e g) (z₀ : Word (zero A) e z)
    (o : IsOrd b) (n : Le m d)
    (l : Splice f g m e v) (r : Splice w z m e v')
    (internal : mem (zero A) m → ∃ y, Address w m y ∧ y ≠ zero A) :
    Reflects D t b v v' := by
  obtain ⟨_,_,a,c,h⟩ := l
  have y := p.high g₀ z₀ w₀ o n c r internal
  have r' := r
  obtain ⟨_,_,a',_,h'⟩ := r
  exact Reflects.join (q.crop f₀ o n a a' (fun _ h => (h' _).mpr (.inl h))
    (fun _ t _ => r'.low w₀ z₀ n t) (fun h => (SetTree.irrefl _ h).elim)) y h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.plug (q : Reflects D t b f w) (f₀ : Word (zero A) d f)
    (w₀ : Word (zero A) d w) (o : IsOrd b) (n : Le e d)
    (r₀ : Word (zero A) m y') (tail : Word e a z') (g : Word (zero A) a v')
    (l : Plug y z f m e v) (r : Plug y' z' w m e v')
    (internal : mem (zero A) m → ∃ j, Address y' m j ∧ j ≠ zero A)
    (front : Reflects D t b y v') (last₀ : Reflects D t b z v') :
    Reflects D t b v v' := by
  obtain ⟨_,_,k,j,h⟩ := l
  have r' := r
  obtain ⟨_,_,a',g',h'⟩ := r
  refine Reflects.join (Reflects.join front (q.crop f₀ o n k a'
    (fun _ h => (h' _).mpr (.inl ((g' _).mpr (.inr h))))
    (fun _ a _ => r'.absolute r₀ tail w₀ n a) ?_) j) last₀ h
  intro pos
  obtain ⟨i₀,y,b⟩ := internal pos
  obtain ⟨_,_,u⟩ := y
  have l := (h' _).mpr (.inl ((g' _).mpr (.inl u.1)))
  exact ⟨⟨_,_,_,l,u.2⟩,fun h => b (Address.unique g (x:=i₀) ⟨_,_,l,u.2⟩ h)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllPrivate.reflects (q : AllPrivate w) (p : Word a e w)
    (k : ∀ x, mem x w → mem x z) : Reflects D t b w z := by
  intro m j y v
  obtain ⟨_,_,rfl⟩ := q _ _ ⟨_,_,v,(p.limits v).2.1,.inr rfl⟩
  exact .inr (.inl ⟨_,_,rfl,k _ v⟩)

#print axioms Reflects.plug
#print axioms Reflects.splice

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
