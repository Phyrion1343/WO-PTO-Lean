import OneYTruth.WeakTR.PortTailStart

/-! The actual parent of an issuing bare leaf cannot already have a registered child forest. -/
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
theorem Preserved.replaced (r : Preserved p₀ f l₀ u p₁ f' l₁) (t : mem v u) :
    Replaced u v p₀ f l₀ p₁ f' l₁ := by
  refine ⟨fun _ _ n => (r.parent n).symm,fun _ n _ => (r.word n).symm,
    fun _ n _ _ => (r.label n).symm,?_⟩
  rintro k ⟨_,h⟩
  exact ⟨_,(r.label t).mp h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Preserved.from_erase (r : Preserved p₀ f l₀ u p₁ f' l₁)
    (a : Exact (lookup p₀) u p₂) (b : Exact (lookup f) u W₀)
    (c : Exact (lookup l₀) u l₂) : Preserved p₂ W₀ l₂ u p₁ f' l₁ :=
  ⟨fun h => (r.parent h).trans (a.before _ _ h),
   fun h => (r.word h).trans (b.before _ _ h),
   fun h => (r.label h).trans (c.before _ _ h)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem DeltaLabels.on_prefix (frm : Frame d p₀ f l₀) (edge : lookup p₀ i j)
    (x : Exact (lookup l₀) i l₂) (k : DeltaLabels p₀ l₀ i m l₃) :
    Exact (WriteMark l₂ j m) i l₃ := by
  intro z
  refine (k z).trans ?_
  have l (a) : lookup p₀ i a ↔ a = j := ⟨fun q => frm.tree.single q edge,by rintro rfl; exact edge⟩
  simp only [DeltaAt,WriteMark,l,ne_eq]
  refine exists_congr fun v => exists_congr fun t => and_congr_right fun _ =>
    and_congr_right fun n => ?_
  simp only [← x.before _ _ n]

variable (pr : Projection J D scene g h a d p₀ f l₀ e p₁ f' l₁)
    (last₀ : D i v) (end₀ : Register.Later v e)
    (pv : Exact (lookup p₀) i p₂) (pw : Exact (lookup p₁) v p₃)
    (vis : Frame i p₂ W₀ l₂) (raw : Frame v p₃ W₁ l₃)
include pr last₀ end₀ pv pw vis raw

theorem Projection.fresh (_b : Short D i j w) (q : lookup p₀ i j) :
    Tip (Short D i) p₂ v p₃ j v := by
  refine ⟨.inr rfl,fun _ _ a => (pr.spine.lt a.2 last₀).mp a.1,?_⟩
  intro z n
  refine iff_of_false ?_ (fun t => t n)
  intro h
  obtain ⟨m,r⟩ := (pr.retain_all s last₀ end₀ pv pw vis raw z).mp ⟨n,h⟩
  exact Spine.clean pr.raw.tree last₀ end₀ (.edge q) m r

#print axioms Projection.fresh
#print axioms DeltaLabels.on_prefix

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
