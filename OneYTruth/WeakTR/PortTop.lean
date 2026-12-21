import OneYTruth.WeakTR.PortBGood

/-! The height of a nonempty type A table is read from its own graph. Other saved states cannot change it. -/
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
theorem CeilingAt.unique (p : CeilingAt t b) (q : CeilingAt t e) (o : IsOrd e) :
    b = e := by
  obtain ⟨_,_,_,m⟩ := p.1
  obtain ⟨_,_,_,n⟩ := q.1
  exact (q.2 _ _ _ _ m).same (p.2 _ _ _ _ n) o

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem table_ceiling (tab : Archive b good lib t)
    (x₀ : mem x good) (n : WordAt b d r b) (u : mem r b) : CeilingAt t b := by
  obtain ⟨k,v,h⟩ := ordinal_next n.pivot
  have kb : Le k b := by
    rcases SetTree.Build.compare _ _ v n.1 with q|q|q
    · exact .inl q
    · exact .inr q
    exact (opposite n.pivot (h.2 b q) u).elim
  constructor
  · refine ⟨d,b,replyA r x,(tab.exact _ _).mpr (query_iff.mpr ?_)⟩
    exact ⟨⟨n.1,n.2.1,n.2.2.1.chain (.inl u) n.1,.inr rfl,.inr rfl⟩,
      n.2.2.1.up n.1 u,.inr ⟨rfl,r,k,x,n.2.2.1,h,kb,x₀,rfl⟩⟩
  intro m r' j y p
  exact (query_iff.mp ((tab.exact _ _).mp p)).1.2.2.2.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem StarMask.compare (p : StarMask t b w z) (o : IsOrd b) :
    Facing (Change b t d r b) w z := by
  intro a c x m
  rcases p _ _ _ m with h|⟨rfl,k,l⟩
  · exact .inl h
  exact .inr fun i v => ⟨_,l _ v,change_iff.mpr (.inr (.inr ⟨rfl,rfl,v.2.chain k o⟩))⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MakeA.template (p : MakeA t b d r x y) : IsTemplate d y := by
  obtain ⟨_,_,_,_,_,_,rfl,h,_⟩ := p
  exact ⟨_,_,_,_,rfl,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem side_pays (n : WordAt b d r b) (ih : Accepted (Endorsed J) t d r b)
    (stars : ∀ m, InPort m b → Accepted (Endorsed J) t m m b) :
    Pays (Change b t d r b) J (prior J d) d b := by
  intro w w' c j m v p q cmp h choice
  exact ⟨Facing.guards p q cmp h,Facing.tender p q cmp h n ih stars choice (fun _ _ _ u => u.2)⟩

#print axioms table_ceiling
#print axioms side_pays
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
