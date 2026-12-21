import OneYTruth.WeakTR.PortDelta

/-! A t exit can never receive a tail mark from a δ step. -/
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

variable (frm : Frame d p₀ f l₀) (last₀ : mem u d)
include frm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.exitT (h : mem i d) (p : Kind l₀ i (exitT A)) : Exit (lookup p₀) d f l₀ i := by
  rcases frm.points i h with ⟨c,_⟩|⟨c,_⟩|⟨_,_,q,_⟩|r
  · exact (Ordinary.off_exit frm.data.single (.inl c) p rfl).elim
  · exact (Ordinary.off_exit frm.data.single (.inr c) p rfl).elim
  · rcases q.chip with q|q <;>
      exact (tag₁₂ A (pair_split (q.unique frm.data.single p)).1).elim
  exact r

include last₀

omit frm last₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem DeltaLabels.kind (p : DeltaLabels p₀ l₀ u m l₁) (h : mem i u)
    (q : Kind l₀ i k) : Kind l₁ i k := by
  obtain ⟨n,q⟩ := q
  by_cases y : lookup p₀ u i
  · exact ⟨_,(Exact.get p).mpr ⟨h,_,_,q,.inl ⟨y,rfl⟩⟩⟩
  exact ⟨_,(Exact.get p).mpr ⟨h,_,_,q,.inr ⟨y,rfl⟩⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem DeltaLabels.written (p : DeltaLabels p₀ l₀ u m l₁) (q : lookup p₀ u i) :
    MarkAt l₁ i m := by
  obtain ⟨_,_,l⟩ := frm.mark (frm.tree.inside _ _ last₀ q)
  exact ⟨_,(Exact.get p).mpr ⟨frm.tree.back last₀ q,_,_,l,.inl ⟨q,rfl⟩⟩⟩

omit frm last₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem DeltaLabels.other (p : DeltaLabels p₀ l₀ u m l₁) (n : mem i u)
    (q : ¬lookup p₀ u i) (h : MarkAt l₀ i r) : MarkAt l₁ i r := by
  obtain ⟨_,l⟩ := h
  exact ⟨_,(Exact.get p).mpr ⟨n,_,_,l,.inr ⟨q,rfl⟩⟩⟩

theorem Delta.frame (r : Delta p₀ f l₀ u m z) : Framed z := by
  obtain ⟨_,_,_,rfl,a,b,c⟩ := r
  refine ⟨_,_,_,_,rfl,Truncate.frame s frm last₀
    ⟨a,b,Exact.total c (deltaMap frm last₀ m),fun _ _ l => DeltaLabels.kind c l,?_⟩⟩
  intro i h p
  have v := frm.exitT (frm.tree.ord.1 _ last₀ _ h) p
  exact DeltaLabels.other c h (v.2.2.1 _ last₀) v.2.1

#print axioms Delta.frame
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
