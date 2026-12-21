import OneYTruth.WeakTR.PortOwners

/-! Renaming commutes with the exact seam operation, including interval boundaries of private segments. Addresses need only be transported where they occur. -/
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

def RenameVia (D K J : Class₂ A) :=
  ∀ x y, D x y → ∃ z, K x z ∧ J z y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem change_via (p : RenameVia D K J) (q : ChangeLetter D x y) :
    ∃ z, ChangeLetter K x z ∧ ChangeLetter J z y := by
  rcases q with ⟨_,_,rfl,rfl,t⟩|⟨t,rfl⟩
  · obtain ⟨_,r,e⟩ := p _ _ t
    exact ⟨_,.inl ⟨_,_,rfl,rfl,r⟩,.inl ⟨_,_,rfl,rfl,e⟩⟩
  exact ⟨_,.inr ⟨t,rfl⟩,.inr ⟨t,rfl⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem via (p : RenameVia D K J) (s₀ : Single K) (s₁ : Single J)
    (u : Transport Eq K f g) (w : Transport Eq D f h) (l : OnLetters D f) :
    Transport Eq J g h := by
  intro z
  constructor
  · intro y
    obtain ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩ := (w _).mp y
    obtain ⟨_,a,b⟩ := change_via p t
    exact ⟨_,u.spec.mpr ⟨_,_,_,m,rfl,rfl,a⟩,_,_,_,_,_,_,rfl,rfl,rfl,rfl,b⟩
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
  obtain ⟨_,_,_,n,rfl,rfl,v⟩ := u.spec.mp m
  obtain ⟨_,r⟩ := l.full n
  obtain ⟨_,a,b⟩ := change_via p r
  obtain rfl := v.single a s₀
  obtain rfl := t.single b s₁
  exact w.spec.mpr ⟨_,_,_,n,rfl,rfl,r⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem relabel_cut (p : Transport Eq D f g)
    (q : Restrict f a b h) (r : Restrict g a b h') : Transport Eq D h h' := by
  intro z
  constructor
  · intro v
    obtain ⟨_,m,_,_,_,_,_,rfl,rfl,u⟩ := (r _).mp v
    obtain ⟨_,_,_,l,rfl,rfl,t⟩ := p.spec.mp m
    exact ⟨_,q.spec.mpr ⟨_,_,l,u⟩,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
  rintro ⟨_,m,_,_,_,_,_,_,rfl,rfl,rfl,rfl,t⟩
  obtain ⟨_,_,l,u⟩ := q.spec.mp m
  exact r.spec.mpr ⟨_,_,p.spec.mpr ⟨_,_,_,l,rfl,rfl,t⟩,u⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem relabel_join (p : Transport Eq D f f') (q : Transport Eq D g g')
    (a : Join f g h) (b : Join f' g' h') : Transport Eq D h h' := by
  intro z
  rw [b z,p z,q z]
  simp only [show ∀ x, mem x h ↔ mem x f ∨ mem x g from a,or_and_right,exists_or]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem relabel_splice (p : Transport Eq D f f') (q : Transport Eq D g g')
    (a : Splice f g m e h) (b : Splice f' g' m e h') : Transport Eq D h h' := by
  obtain ⟨_,_,l,v,u⟩ := a
  obtain ⟨_,_,r,w,t⟩ := b
  exact relabel_join (relabel_cut p l r) (relabel_cut q v w) u t

#print axioms via
#print axioms relabel_splice
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
