import OneYTruth.WeakTR.PortParcelEnd

/-! All earlier registered histories survive a move in the last hidden forest, including on exit. -/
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


theorem Tip.before (t : Tip D p₀ e p₁ i u)
    (sp : Spine D d p₀ e p₁) (q : Preorder (lookup p₀) d) (l : Preorder (lookup p₁) e)
    (ne : j ≠ i) (n : mem w e) (h : Hidden D p₀ p₁ j w) : mem w u := by
  by_contra k
  exact ne (Hidden.unique s sp q l h ((t.range _ n).mpr k))

variable (sp : Spine D d p₀ e p₁) (vis : Preorder (lookup p₀) d)
    (src : Preorder (lookup p₁) e) (tgt : Preorder (lookup p₂) e')
    (old : Tip D p₀ e p₁ i u) (same : SameBefore u p₁ p₂)
    (end₀ : Le u e')
include sp vis src tgt old same end₀

variable (new₀ : Tip D p₀ e' p₂ i u) (ne : j ≠ i)
include new₀ ne

theorem Tip.other (z : Obj A) :
    (mem z e ∧ Hidden D p₀ p₁ j z) ↔ (mem z e' ∧ Hidden D p₀ p₂ j z) := by
  constructor
  · rintro ⟨n,h⟩
    have a := old.before s sp vis src ne n h
    exact ⟨end₀.down tgt.ord a,(same.hidden s src old.limit tgt end₀ a).mp h⟩
  rintro ⟨n,h⟩
  have a := new₀.before s (old.spine sp tgt end₀ same) vis tgt ne n h
  exact ⟨old.limit.down src.ord a,(same.hidden s src old.limit tgt end₀ a).mpr h⟩

variable (keep : ∀ z, mem z u → (∀ w, lookup f' z w ↔ lookup W₀ z w) ∧
      (j ≠ i → Hidden D p₀ p₁ j z → ∀ x, lookup l₁ z x → lookup l₂ z x))
include keep

theorem Occupies.other (t : Occupies D p₀ j w e p₁ f' l₁ y) :
    Occupies D p₀ j w e' p₂ W₀ l₂ y := by
  obtain ⟨b,r,f,l,h,rfl,t,z,k,g⟩ := t
  have cut {a v} (m : Image h (zero A) a v) : mem v u :=
    old.before s sp vis src ne (k.ends m).2 ((g _).mp ⟨_,m⟩).2
  refine ⟨_,_,_,_,_,rfl,t,z,⟨k.low,k.single,fun m =>
    ⟨(k.ends m).1,end₀.down tgt.ord (cut m)⟩,k.all,fun a b => k.lt a b,?_,?_,?_⟩,?_⟩
  · intro a v x m
    exact (same _ _ (cut m)).symm.trans (k.parent m)
  · intro a v x m n
    exact (keep v (cut m)).2 ne ((g _).mp ⟨_,m⟩).2 x (k.label m n)
  · intro a v x y m n q
    exact k.word m n (((keep v (cut m)).1 y).mpr q)
  intro v
  exact (g v).trans (old.other s sp vis src tgt same end₀ new₀ ne v)

theorem Receipt.other (t : Receipt J D scene g h a p₀ j w e p₁ f' l₁ m n₀) :
    Receipt J D scene g h a p₀ j w e' p₂ W₀ l₂ m n₀ := by
  rcases t with ⟨rfl,k⟩|⟨y,l,q⟩
  · refine .inl ⟨rfl,?_⟩
    intro v n h
    obtain ⟨p,t⟩ := (old.other s sp vis src tgt same end₀ new₀ ne v).mpr ⟨n,h⟩
    exact k _ p t
  exact .inr ⟨y,l.other s sp vis src tgt old same end₀ new₀ ne keep,q⟩

#print axioms Receipt.other

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
