import OneYTruth.WeakTR.PortMirrorRetain

/-! Only the part below the queried boundary is copied literally. -/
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
theorem Reflects.lower (rel : Reflects D lib base h h')
    (x : Word (zero A) d h) (y : Word (zero A) d h') (o : IsOrd base)
    (n : Le a d) (l : Le m a) (p : ∃ y, Address h' m y)
    (k : Restrict h r m w) (k' : Restrict h' r a w')
    (add : ∀ v, mem v w' → mem v z)
    (keep : ∀ i, Span r m i → ∀ y, AtPos z i y ↔ AtPos h' i y)
    (left : mem (zero A) r → (∃ y, Address z r y) ∧ ¬Address z r (zero A)) :
    Reflects D lib base w z := by
  exact Reflects.retain rel x o (l.chain n x.finish) k
    (fun _ _ _ _ _ b t i => add _ (Restrict.lower_keep y l n k' p b t i)) keep left

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.segment (h : Uniform m a (privateName lib v) w)
    (p : OldSegment base z v m a) : Reflects D lib base w z := by
  intro i j x k
  obtain ⟨rfl,rfl,rfl⟩ := h.segment k
  exact .inr (.inr (.inr ⟨_,rfl,p⟩))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem OldSegment.bound (p : OldSegment base h' v m a)
    (x : Word (zero A) d h') (n : Le a d) (q : Word (zero A) r f')
    (tail : Word a c g) (b : Plug f' g h' r a z)
    (l : mem i a) (hi : Hi m r i)
    (t : mem (zero A) r → ∃ y, Address f' r y ∧ y ≠ zero A) :
    OldSegment base z v i a :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.plug q x n tail b (.inr rfl) l hi t⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Reflects.clipped_plug (rel : Reflects D lib base h h')
    (x : Word (zero A) d h) (y : Word (zero A) d h') (o : IsOrd base)
    (n : Le a d) (l : Le m a) (p : ∃ y, Address h' m y)
    (q : Word (zero A) r f') (tail : Word a c g') (z₀ : Word (zero A) c z)
    (b : Plug f' g' h' r a z) (j : Plug f g h r m w)
    (_lt : Le r m) (t : mem (zero A) r → ∃ y, Address f' r y ∧ y ≠ zero A)
    (front : Reflects D lib base f z) (back : Reflects D lib base g z) :
    Reflects D lib base w z := by
  obtain ⟨_,_,k,i,u⟩ := j
  obtain ⟨_,_,k',i',u'⟩ := id b
  refine Reflects.join (Reflects.join front (Reflects.lower rel x y o n l p k k'
    (fun _ v => (u' _).mpr (.inl ((i' _).mpr (.inr v)))) ?_ ?_) i) back u
  · intro v s v'
    exact b.absolute q tail y n (between (n.ord x.finish) (.inr rfl) l s)
  intro pos
  obtain ⟨_,v,e⟩ := t pos
  obtain ⟨_,_,r₀⟩ := v
  have a₀ := (u' _).mpr (.inl ((i' _).mpr (.inl r₀.1)))
  have b₀ : Address z r _ := ⟨_,_,a₀,r₀.2⟩
  exact ⟨⟨_,b₀⟩,fun u => e (Address.unique z₀ b₀ u)⟩

#print axioms Reflects.clipped_plug

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
