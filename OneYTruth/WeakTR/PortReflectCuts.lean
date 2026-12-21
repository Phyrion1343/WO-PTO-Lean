import OneYTruth.WeakTR.PortReflectA

/-! Reflection of a cropped old-name interval when its left edge is covered by genuine internal addresses. -/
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
theorem Reflects.changeMap (q : Reflects D t b f w) (u : Word (zero A) d f)
    (c : ∀ i v, D i v → (∃ j, Address f j i) → K i v) : Reflects K t b f w := by
  intro m k x a
  rcases q _ _ _ a with ⟨i,v,rfl,y,l⟩|h
  · exact .inl ⟨_,_,rfl,c _ _ y ⟨_,_,_,a,(u.limits a).2.1,.inr rfl⟩,l⟩
  exact .inr h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.crop (q : Reflects D t b f w)
    (p : Word (zero A) d f) (o : IsOrd b) (l : Le e d)
    (cut : Restrict f c e g) (cut' : Restrict w c e g')
    (add : ∀ y, mem y g' → mem y z)
    (keep : ∀ i, Span c e i → ∀ y, AtPos z i y ↔ AtPos w i y)
    (left : mem (zero A) c → (∃ y, Address z c y) ∧ ¬Address z c (zero A)) :
    Reflects D t b g z := by
  intro u v x a
  obtain ⟨m,k,h,i⟩ := cut.spec.mp a
  have h₀ := (p.limits h).2.2.ord p.finish
  have e₀ := l.ord p.finish
  rcases q _ _ _ h with ⟨j,y,rfl,n,r⟩|⟨t',r,rfl,r₀⟩|⟨rfl,rfl,rfl,r₀⟩|⟨r,rfl,g₀,g₁,g₂,r₀⟩
  · exact .inl ⟨_,_,rfl,n,fun _ s => (keep _ (i.new e₀ s) _).mpr (r _ (i.old h₀ s))⟩
  · exact .inr (.inl ⟨_,_,rfl,add _ (cut'.spec.mpr ⟨_,_,r₀,i⟩)⟩)
  · have t₀ := i.old h₀ (i:=v) ⟨i.2.2,.inr rfl⟩
    have eq := t₀.2.same (first_le (t₀.2.ord h₀) t₀.1) h₀
    subst v
    have eq := ((SetTree.successor _ _ _).mp i.2.2).resolve_left (SetTree.zero _ _)
    subst u
    exact .inr (.inr (.inl ⟨rfl,rfl,rfl,(keep _ (i.new e₀ ⟨z_one _,.inr rfl⟩) _).mpr r₀⟩))
  exact .inr (.inr (.inr ⟨_,rfl,g₀,g₁,i.2.1.1.chain g₂ o,
    r₀.left_cover h₀ i.2.1.1 i.2.2 i.1 (fun _ s => keep _ (between e₀ (.inr rfl)
      i.2.1.2.1 s)) left⟩))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.high (q : Reflects D t b f w)
    (p : Word (zero A) d f) (u : Word (zero A) d w)
    (v : Word (zero A) e w') (o : IsOrd b)
    (n : Le m e) (cut : Restrict f m d g) (r : Splice w' w m d z)
    (internal : mem (zero A) m → ∃ y, Address w' m y ∧ y ≠ zero A) :
    Reflects D t b g z := by
  have k := r
  obtain ⟨_,_,_,c,j⟩ := r
  refine q.crop p o (.inr rfl) cut c (fun _ h => (j _).mpr (.inr h))
    (fun _ t _ => k.high v u n t) ?_
  intro pos
  obtain ⟨_,y,m'⟩ := internal pos
  exact ⟨⟨_,(k.low v u n ⟨pos,.inr rfl⟩).mpr y⟩,
    fun h => m' (Address.unique v y ((k.low v u n ⟨pos,.inr rfl⟩).mp h))⟩

#print axioms Reflects.crop
#print axioms Reflects.high

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
