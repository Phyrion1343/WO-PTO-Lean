import OneYTruth.WeakTR.PortScope

/-! No copying, heating or private installation can raise the outer arity of the host. -/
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
theorem Narrow.iff_letter : Narrow a w ↔
    ∀ i x, AtPos w i x → (x = formal A ∨ x = star A) → Le i a := by
  constructor
  · rintro p i x q (rfl|rfl)
    · exact p i (.inl q)
    exact p i (.inr q)
  rintro p i (h|h)
  · exact p _ _ h (.inl rfl)
  exact p _ _ h (.inr rfl)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Narrow.move (p : Narrow a w) (k : Transport D K w z)
    (u : Single D) (v : Stays D w) : Narrow a z := by
  refine Narrow.iff_letter.mpr ?_
  rintro i x ⟨_,_,q,l⟩ m
  have n : Outside x := m.imp id Or.inl
  obtain ⟨_,_,_,q,h,g,c⟩ := k.spec.mp q
  rcases c with ⟨_,_,_,b,_⟩|⟨b,rfl⟩
  · exact (n.ne _ b).elim
  obtain ⟨j,y⟩ := v _ _ _ q b
  obtain rfl := u h j
  obtain rfl := u g y
  exact Narrow.iff_letter.mp p _ _ ⟨_,_,q,l⟩ m

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Narrow.copy (p : Narrow a w) (k : Transport Eq K w z) : Narrow a z :=
  p.move k (fun _ _ _ p q => p.symm.trans q) (fun _ _ _ _ _ => ⟨rfl,rfl⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Narrow.splice (p : Narrow a w) (q : Narrow a z) (v : Word (zero A) c w)
    (u : Word (zero A) d z) (k : Le m c) (r : Splice w z m d h) : Narrow a h := by
  refine Narrow.iff_letter.mpr ?_
  intro i x t n
  rcases (r.read v u k).mp t with l|l
  · exact Narrow.iff_letter.mp p _ _ l.2 n
  exact Narrow.iff_letter.mp q _ _ l.2 n

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllReal.narrow (p : AllReal f) : Narrow a f := by
  refine Narrow.iff_letter.mpr ?_
  intro i x t n
  obtain ⟨_,m⟩ := p _ _ t
  exact (Outside.ne (n.imp id Or.inl) _ m).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem AllPrivate.narrow (p : AllPrivate f) : Narrow a f := by
  refine Narrow.iff_letter.mpr ?_
  intro i x t n
  obtain ⟨_,_,m⟩ := p _ _ t
  rcases n with rfl|rfl <;> exact (private_outer _ _ _ m.symm).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plain.narrow (p : Plain w) : Narrow a w := by
  obtain ⟨_,_,_,_,u,⟨_,_,k⟩,t⟩ := p
  refine Narrow.iff_letter.mpr ?_
  intro i x z n
  rcases t.read.mp z with j|j
  · exact Narrow.iff_letter.mp u.2.narrow _ _ j n
  exact Narrow.iff_letter.mp k.narrow _ _ j n

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Narrow.plug (p : Narrow a w) (q : Narrow a z) (k : Narrow a h)
    (u : Word (zero A) b h) (l : Le e b) (r : Plug w z h m e f) : Narrow a f := by
  refine Narrow.iff_letter.mpr ?_
  intro i x t n
  rcases (r.read u l).mp t with (v|v)|v
  · exact Narrow.iff_letter.mp p _ _ v n
  · exact Narrow.iff_letter.mp k _ _ v.2 n
  exact Narrow.iff_letter.mp q _ _ v n

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Bind.narrow (k : Narrow a h) (u : Word (zero A) b h) (l : Le e b)
    (r : Bind D e w h f) : Narrow a f := by
  rcases r with ⟨p,t⟩|⟨_,_,_,_,⟨_,v,⟨_,_,g⟩,_⟩,t,q⟩
  · exact p.narrow.copy t
  exact (v.2.narrow.copy t).plug g.narrow k u l q

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem TemplateWord.narrow (p : TemplateWord a w) : Narrow a w := by
  rcases p with p|⟨_,_,_,_,v,⟨_,_,g⟩,_,c,q⟩
  · exact p.narrow
  refine v.2.narrow.plug g.narrow ?_ c.1 (.inr rfl) q
  rintro i (⟨_,_,y⟩|⟨_,_,y⟩) <;> exact (c.1.span y).2

#print axioms TemplateWord.narrow
#print axioms Bind.narrow

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
