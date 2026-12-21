import OneYTruth.WeakTR.PortTreeDown

/-! The static forest stays rooted with depth at most two. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

def Shallow (d p : Obj A) :=
  ∀ i j k, mem i d → lookup p i j → lookup p j k → k = zero A

def SmallTree (d p : Obj A) :=
  mem (zero A) d ∧ Rooted (lookup p) d ∧ Shallow d p

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SmallTree.path (r : SmallTree d p₀) (frm : Frame d p₀ f l₀)
    (n : mem i d) : Trace (lookup p₀) i (zero A) := by
  by_cases h : i = zero A
  · subst i
    exact .refl _ _
  obtain ⟨j,p⟩ := r.2.1 _ n h
  by_cases u : j = zero A
  · exact .edge (u ▸ p)
  obtain ⟨k,q⟩ := r.2.1 _ (frm.tree.inside _ _ n p) u
  obtain rfl := r.2.2 _ _ _ n p q
  exact (Trace.edge p).trans (.edge q)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SmallTree.depth (r : SmallTree d p₀) (frm : Frame d p₀ f l₀) :
    Depth d p₀ 2 (zero A) := by
  intro i n p j _ q k nk u
  obtain rfl := r.2.2 _ _ _ nk u q
  exact frm.tree.empty n _ p

omit [Nonempty R] in
theorem Rewrite.small (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
    (src : Frame d p₀ f l₀) (tgt : Frame e p₁ f' l₁) (r : SmallTree d p₀) :
    SmallTree e p₁ := by
  rcases rw₀ with ⟨tip,ne,rfl,p,_⟩|⟨_,_,_,_,_,_,lock,sm,ed,_⟩
  · refine ⟨(at_zero (member_ord src.tree.ord tip.1)).resolve_left (Ne.symm ne),?_,?_⟩
    · intro i n h
      obtain ⟨_,q⟩ := r.2.1 i (src.tree.ord.1 _ tip.1 _ n) h
      exact ⟨_,(p.before _ _ n).mp q⟩
    intro i j k n u v
    exact r.2.2 _ _ _ (src.tree.ord.1 _ tip.1 _ n) ((p.before _ _ n).mpr u)
      ((p.before _ _ (tgt.tree.inside _ _ n u)).mpr v)
  refine ⟨sm.target s (sm.original s r.1),?_,?_⟩
  · intro v n ne
    obtain ⟨k,i,l,m,t⟩ := sm.all s n
    have h : i ≠ zero A := by
      rintro rfl
      exact ne (sm.single k t (sm.keep_zero s lock l))
    obtain ⟨j,p⟩ := r.2.1 i m h
    obtain ⟨w,u⟩ := sm.full l (src.tree.inside _ _ m p)
    exact ⟨w,(image_parent s sm ed src u t).mp p⟩
  intro v w z n p q
  obtain ⟨k,i,l,m,t⟩ := sm.all s n
  rw [Encodes.eq ed,sibling_iff s src sm t] at p
  obtain ⟨_,a,u⟩ := p
  rw [Encodes.eq ed,sibling_iff s src sm u] at q
  obtain ⟨_,b,v⟩ := q
  obtain rfl := r.2.2 _ _ _ m a b
  exact sm.single k v (sm.keep_zero s lock l)

#print axioms Rewrite.small

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
