import OneYTruth.WeakTR.PortMatchGraft

/-! A paid answer may be issued without altering the private information of the template. -/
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

variable (cmp₀ : Aligned L d f f') (frm : Frame d p₀ f' l₀)
include cmp₀ frm

theorem Aligned.install (last₀ : mem u d) (bound₀ : SizeAt f' u b) (le₀ : Le a b)
    (q : Install p₀ f' l₀ u a v z) (r : Framed z) :
    ∃ y, Install p₀ f l₀ u a v y ∧ AlignedState L y z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,tmp,o,b,rfl,c,g,t⟩ := q
  obtain ⟨_,_,_,_,eq,n⟩ := r
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨_,w⟩ := (cmp₀.left.2 _ last₀).exists
  obtain ⟨_,u,k⟩ := cmp₀.carry s frm last₀ tmp (scale_iff.mp o) w b bound₀ le₀ t
  exact ⟨_,⟨_,_,_,_,_,_,_,_,_,_,rfl,tmp,o,w,rfl,c,g,u⟩,
    _,_,_,_,_,rfl,rfl,k.frame n,n,k⟩

omit cmp₀ frm in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem paid_bound (p : Paid J w j m z) : mem m j := by
  rcases p with ⟨_,_,_,_,_,l,_⟩|p
  · exact l.2.1
  exact p.2.2.1

omit cmp₀ frm in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem paid_at (p : Paid J w j m z) (q : Word (zero A) d w) : InPort j d := by
  rcases p with ⟨_,_,_,_,_,l,_⟩|⟨(⟨_,_,l⟩|⟨_,_,l⟩),_⟩ <;> exact q.span l

def MayRead (f l u j : Obj A) :=
  (Kind l u (normal A) ∧ SizeAt f u j) ∨
  (Kind l u (solid A) ∧ ∃ b, SizeAt f u b ∧ InPort j b)

omit frm in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Aligned.may : MayRead f l₀ u j ↔ MayRead f' l₀ u j := by
  unfold MayRead
  rw [cmp₀.sizes]

omit cmp₀ frm in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MayRead.position (p : MayRead f l₀ u j) (q : Frame d p₀ f l₀)
    (w : SizeAt f u b) : InPort j b := by
  rcases p with ⟨_,t⟩|⟨_,_,t,l⟩
  · obtain rfl := t.unique q.words w
    have a := (Exists.choose_spec w).1
    obtain ⟨_,c,y⟩ := (q.points _ (q.full.domain a)).positive
    obtain rfl := c.unique q.words t
    exact ⟨y,.inr rfl⟩
  obtain rfl := t.unique q.words w
  exact l

#print axioms Aligned.install
#print axioms MayRead.position
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
